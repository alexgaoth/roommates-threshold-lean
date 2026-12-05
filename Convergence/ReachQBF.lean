import Convergence.ReachQBFDefs

/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Completeness Direction (`reach_qbf_complete`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module proves the completeness direction (`reach_qbf_complete`): if `Φ.eval = true`,
then a `k`-stable matching is reachable from `qbfStart Φ k` in
`(qbfGraph Φ hk, (qbfProfile Φ hk).rank)`. Together with soundness
(`Convergence.ReachQBFSoundEnd`) and `Convergence.ReachQBFIff`, this gives the equivalence
with `Φ.eval = true` on at most `104 * Φ.size + 4 * k` vertices (`card_QBFV_le`).

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula with a CNF matrix (`QBF.eval Φ = true`)
   is PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the instance `(qbfGraph Φ hk, qbfProfile Φ hk, qbfStart Φ k)`
   is built in polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search using
   polynomial space (Savitch 1970); together with this upper bound (not formalized in Lean),
   the problem is PSPACE-complete.

Scope and limits:
- One fixed start matching `qbfStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered (`card_QBFV_le`
  is linear in `k`), and no statement is made for `k = 1`, where reachability to a `1`-stable
  matching is polynomial-time solvable (Irving 1985; Gusfield and Irving 1989 §4.5.2;
  Diamantoudi, Miyagawa and Xue 2004).
- Incomplete preference lists (`qbfGraph Φ hk` is not `⊤`); complete lists are not formalized here.
- No constant bound on the maximum degree of `qbfGraph Φ hk` is proved (the `4 * (k - 1)`
  padding vertices are shared across core vertices).

Closest earlier work:
- V. Mirrokni and A. Skopalik, EC 2009 (arXiv:0902.0382): PSPACE-completeness of weak
  acyclicity (absence of non-singleton sink equilibria) for classes of succinctly represented
  games (weighted/player-specific congestion, anonymous, and many-to-one cardinal-utility
  two-sided market games under unilateral Nash dynamics).
- A. Fabrikant, C. Papadimitriou and K. Talwar, STOC 2004: complexity of pure Nash equilibria
  and dynamics in congestion games.
- M. Hoefer and L. Wagner, "Locally stable marriage with strict preferences", ICALP 2013
  (arXiv:1207.1265): NP-hardness and exponential path lengths for locally stable matching in
  a model with a visibility rule.
-/

namespace Roommates.Convergence.ReachQBF

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfilePi2

-- Section 4: Completeness (`Φ.eval = true → ∃ μ', KReachable ... ∧ IsKStable ...`)

/-- Rank function shorthand for `qbfProfile Φ hk`. -/
abbrev qbfRank (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : QBFV Φ k → QBFV Φ k → ℕ :=
  (qbfProfile Φ hk).rank

theorem qbfRank_eq_listRank (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (x y : QBFV Φ k) :
    qbfRank Φ hk x y = listRank (qbfPref Φ k) x y := rfl

theorem portVertList_length_le (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (s : ℕ) (pv : PortV) :
    (portVertList Φ k v kind s pv).length ≤ 1 := by
  unfold portVertList; cases findPort (compileProg Φ) v kind s <;> simp

theorem portVertList_eq_singleton {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {kind : PortKind} {s : ℕ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some f) (pv : PortV) :
    portVertList Φ k v kind s pv = [.inl (.mod (f pv))] := by
  simp [portVertList, hf]

theorem idxOf_append_cons {α : Type*} [DecidableEq α] {l1 l2 : List α} {a : α}
    (hnd : (l1 ++ a :: l2).Nodup) : (l1 ++ a :: l2).idxOf a = l1.length := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
    have hxa : x ≠ a := fun h => hnd.1 (Or.inr (Or.inl h))
    simp only [List.cons_append, List.idxOf_cons_ne _ hxa, ih hnd.2, List.length_cons]

theorem qbfRank_pos {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {x y : QBFV Φ k} {l1 l2 : List (QBFV Φ k)}
    (heq : qbfPref Φ k x = l1 ++ y :: l2) :
    qbfRank Φ hk x y = l1.length + 1 := by
  have hmem : y ∈ qbfPref Φ k x := by rw [heq]; simp
  rw [qbfRank_eq_listRank, listRank_of_mem (qbfPref Φ k) (qbfPref_irrefl Φ hk) hmem]
  have hnd : (l1 ++ y :: l2).Nodup := heq ▸ qbfPref_nodup Φ hk x
  rw [heq, idxOf_append_cons hnd]

theorem qbfRank_self_eq {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (x : QBFV Φ k) :
    qbfRank Φ hk x x = (qbfPref Φ k x).length + 1 := by
  rw [qbfRank_eq_listRank, listRank_self]

theorem qbfRank_gap_self {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {x y : QBFV Φ k}
    {l1 l2 : List (QBFV Φ k)} (heq : qbfPref Φ k x = l1 ++ y :: l2)
    (hgap : k ≤ l2.length + 1) :
    qbfRank Φ hk x y + k ≤ qbfRank Φ hk x x := by
  rw [qbfRank_pos hk heq, qbfRank_self_eq hk, heq]
  simp only [List.length_append, List.length_cons]; omega

theorem qbfRank_gap_pair {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {x y z : QBFV Φ k}
    {l1 l2 l3 : List (QBFV Φ k)} (heq : qbfPref Φ k x = l1 ++ y :: l2 ++ z :: l3)
    (hgap : k ≤ l2.length + 1) :
    qbfRank Φ hk x y + k ≤ qbfRank Φ hk x z := by
  have heq1 : qbfPref Φ k x = l1 ++ y :: (l2 ++ z :: l3) := by simpa [List.append_assoc] using heq
  have heq2 : qbfPref Φ k x = (l1 ++ y :: l2) ++ z :: l3 := by simpa [List.append_assoc] using heq
  rw [qbfRank_pos hk heq1, qbfRank_pos hk heq2]
  simp only [List.length_append, List.length_cons]; omega

theorem qbfRank_not_gap_pair {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {x y z : QBFV Φ k}
    {l1 l2 l3 : List (QBFV Φ k)} (heq : qbfPref Φ k x = l1 ++ y :: l2 ++ z :: l3)
    (hgap : l2.length + 1 < k) :
    ¬(qbfRank Φ hk x y + k ≤ qbfRank Φ hk x z) := by
  have heq1 : qbfPref Φ k x = l1 ++ y :: (l2 ++ z :: l3) := by simpa [List.append_assoc] using heq
  have heq2 : qbfPref Φ k x = (l1 ++ y :: l2) ++ z :: l3 := by simpa [List.append_assoc] using heq
  rw [qbfRank_pos hk heq1, qbfRank_pos hk heq2]
  simp only [List.length_append, List.length_cons]; omega

theorem qbfRank_not_gap_rev {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {x y z : QBFV Φ k}
    {l1 l2 l3 : List (QBFV Φ k)} (heq : qbfPref Φ k x = l1 ++ z :: l2 ++ y :: l3) :
    ¬(qbfRank Φ hk x y + k ≤ qbfRank Φ hk x z) := by
  have heq1 : qbfPref Φ k x = (l1 ++ z :: l2) ++ y :: l3 := by simpa [List.append_assoc] using heq
  have heq2 : qbfPref Φ k x = l1 ++ z :: (l2 ++ y :: l3) := by simpa [List.append_assoc] using heq
  rw [qbfRank_pos hk heq1, qbfRank_pos hk heq2]
  simp only [List.length_append, List.length_cons]; omega

theorem qbfRank_pad_mate {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (p : PadV k) :
    qbfRank Φ hk (.inr p) (.inr (padMate p)) = 1 := by
  have heq : qbfPref Φ k (.inr p) = [] ++ .inr (padMate p) ::
      (((allCoreVerts Φ).filter fun u => (corePref Φ k u).contains (.inr p)).map Sum.inl) := rfl
  simpa using qbfRank_pos hk heq

/-- Execute a single-vertex transfer blocking move `{u, v}` where `u` is single and `v` is matched
to `w ≠ v`, yielding an acceptable matching `μ'` with `(u, v)` matched, `w` single, and all other
vertices unchanged. -/
theorem step_transfer {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) {u v w : QBFV Φ k}
    (hu : μ.val u = u) (hv : μ.val v = w) (hwv : w ≠ v)
    (huv : v ∈ qbfPref Φ k u)
    (hru : qbfRank Φ hk u v + k ≤ qbfRank Φ hk u u)
    (hrv : qbfRank Φ hk v u + k ≤ qbfRank Φ hk v w) :
    ∃ μ' : Matching (QBFV Φ k),
      KBlockingStep (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      μ'.val u = v ∧ μ'.val v = u ∧ μ'.val w = w ∧
      ∀ x, x ≠ u → x ≠ v → x ≠ w → μ'.val x = μ.val x := by
  have hadj : (qbfGraph Φ hk).Adj u v := huv
  have hne : u ≠ v := (qbfGraph Φ hk).ne_of_adj hadj
  have hneq : μ.val u ≠ v := by rw [hu]; exact hne
  have hbp : IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ u v := by
    refine ⟨hadj, hneq, ?_, ?_⟩
    · rwa [hu]
    · rwa [hv]
  let μ' := blockingMove μ hne hneq
  have hstep : KBlockingStep (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' :=
    ⟨hacc, u, v, hbp, rfl⟩
  have hwu : w ≠ u := by intro h; subst h; exact hne (by rw [← hu, ← hv, μ.2 v])
  refine ⟨μ', hstep, hstep.isAcceptable_right, ?_, ?_, ?_, ?_⟩
  · simp [μ', blockingMove, blockingMoveFun]
  · simp [μ', blockingMove, blockingMoveFun, hne.symm]
  · simp [μ', blockingMove, blockingMoveFun, hwu, hwv, hv]
  · intro x hxu hxv hxw
    simp [μ', blockingMove, blockingMoveFun, hxu, hxv, hu, hv, hxw]

/-- Embedding context for a sub-module `M` inside `compileProg Φ`. -/
structure ModCtx (Φ : QBF) (k : ℕ) (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k) : Prop where
  inj : Function.Injective lift
  pref : ∀ u : ModV M, qbfPref Φ k (lift u) = modPref Φ k M caller ret lift u
  ne_caller : ∀ u, lift u ≠ caller
  ne_ret : ∀ u, lift u ≠ ret
  caller_ne_ret : caller ≠ ret
  ne_bit : ∀ u (b : BitV Φ), lift u ≠ .inl (.bit b)
  port_uniq : ∀ v kind s, portCount M v kind s ≤ 1
  port_spec : ∀ v kind s f, findPort M v kind s = some f →
    ∃ g, findPort (compileProg Φ) v kind s = some g ∧ ∀ pv, lift (f pv) = .inl (.mod (g pv))

/-- Module `M` is in its resting matching under `μ`. -/
def ModQuiet {Φ : QBF} {k : ℕ} {M : Prog Φ.qprefix.length} (lift : ModV M → QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  ∀ u : ModV M, μ.val (lift u) = lift (modRest M u)

/-- Bit `v` is closed at Boolean value `b` (`bitMatch0` for `false`, `bitMatch1` for `true`). -/
def BitClosed (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (b : Bool)
    (μ : Matching (QBFV Φ k)) : Prop :=
  ∀ idx : Fin (bitLen Φ v),
    μ.val (.inl (.bit ⟨v, idx⟩)) = .inl (.bit ⟨v, if b then bitMatch1 Φ v idx else bitMatch0 Φ v idx⟩)

/-- All bits are closed according to Boolean assignment `a`. -/
def BitsAt (Φ : QBF) (k : ℕ) (a : Fin Φ.qprefix.length → Bool)
    (μ : Matching (QBFV Φ k)) : Prop :=
  ∀ v : Fin Φ.qprefix.length, BitClosed Φ k v (a v) μ

/-- Relational semantics of a compiled program `M` on Boolean assignments. -/
def ModSucceeds {n : ℕ} : Prog n → (Fin n → Bool) → (Fin n → Bool) → Prop
  | .noop, a, a' => a' = a
  | .fail, _, _ => False
  | .port v .r0 _, a, a' => a v = false ∧ a' = a
  | .port v .r1 _, a, a' => a v = true ∧ a' = a
  | .port v .f01 _, a, a' => a' = Function.update a v true
  | .port v .f10 _, a, a' => a' = Function.update a v false
  | .seq2 m0 m1, a, a' => ∃ a1, ModSucceeds m0 a a1 ∧ ModSucceeds m1 a1 a'
  | .choice m0 m1, a, a' => ModSucceeds m0 a a' ∨ ModSucceeds m1 a a'
  | .forallVar v _ _ body, a, a' =>
      a v = false ∧ a' = a ∧
      ModSucceeds body a a ∧
      ModSucceeds body (Function.update a v true) (Function.update a v true)

theorem modCtx_top (Φ : QBF) (k : ℕ) :
    ModCtx Φ k (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr)) (fun w => .inl (.mod w)) where
  inj _ _ h := CoreV.mod.inj (Sum.inl.inj h)
  pref _ := rfl
  ne_caller _ h := by cases h
  ne_ret _ h := by cases h
  caller_ne_ret h := by cases h
  ne_bit _ _ h := by cases h
  port_uniq := portCount_compileProg_le_one Φ
  port_spec v kind s f hf := ⟨f, hf, fun _ => rfl⟩

/-- Bit vertex shorthand. -/
abbrev bitV (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (i : ℕ) (hi : i < bitLen Φ v) :
    QBFV Φ k :=
  .inl (.bit ⟨v, ⟨i, hi⟩⟩)

theorem bitV_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {i j : ℕ}
    {hi : i < bitLen Φ v} {hj : j < bitLen Φ v} (h : i = j) :
    bitV Φ k v i hi = bitV Φ k v j hj := by
  subst h; rfl

theorem bitV_ne {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {i j : ℕ}
    {hi : i < bitLen Φ v} {hj : j < bitLen Φ v} (h : i ≠ j) :
    bitV Φ k v i hi ≠ bitV Φ k v j hj := by
  intro heq; injection heq with h1; injection h1 with h2; simp at h2; exact h h2

theorem bitLen_eq (Φ : QBF) (v : Fin Φ.qprefix.length) :
    bitLen Φ v = 4 * numReads Φ v + 6 := rfl

theorem bitPref_mid_split {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    {b : ℕ} (h2 : 2 ≤ b) (hlt : b < bitLen Φ v - 1) :
    ∃ lmid ltail,
      qbfPref Φ k (bitV Φ k v b (by omega)) =
        bitV Φ k v (b + 1) (by omega) :: lmid ++
          bitV Φ k v (b - 1) (by omega) :: ltail ∧
      k - 1 ≤ lmid.length ∧ k - 1 ≤ ltail.length := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have heq : qbfPref Φ k (bitV Φ k v b (by omega)) = bitPref Φ k ⟨v, ⟨b, by omega⟩⟩ := rfl
  rw [heq]; unfold bitPref; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  by_cases hge : 3 ≤ b
  · rw [dif_pos hge]
    by_cases hs : (b - 3) / 4 < numReads Φ v
    · rw [dif_pos hs]
      set pol := ((bitReads Φ v)[(b - 3) / 4]'hs).pol
      by_cases hc1 : (pol = false ∧ (b - 3) % 4 = 0) ∨ (pol = true ∧ (b - 3) % 4 = 1)
      · rw [if_pos hc1]
        refine ⟨padBlock Φ k 0,
          portVertList Φ k v (if pol = true then .r1 else .r0) ((b - 3) / 4) .c_ ++ padBlock Φ k 1,
          by simp [List.append_assoc], by simp [padBlock_length], by simp [padBlock_length]⟩
      · rw [if_neg hc1]
        by_cases hc2 : (pol = false ∧ (b - 3) % 4 = 1) ∨ (pol = true ∧ (b - 3) % 4 = 2)
        · rw [if_pos hc2]
          refine ⟨padBlock Φ k 0 ++
              portVertList Φ k v (if pol = true then .r1 else .r0) ((b - 3) / 4) .inp ++ padBlock Φ k 1,
            padBlock Φ k 2,
            by simp [List.append_assoc], by simp [padBlock_length], by simp [padBlock_length]⟩
        · rw [if_neg hc2]
          refine ⟨padBlock Φ k 0, padBlock Φ k 1,
            by simp [List.append_assoc], by simp [padBlock_length], by simp [padBlock_length]⟩
    · rw [dif_neg hs]
      refine ⟨padBlock Φ k 0, padBlock Φ k 1,
        by simp [List.append_assoc], by simp [padBlock_length], by simp [padBlock_length]⟩
  · rw [dif_neg hge]
    refine ⟨padBlock Φ k 0, padBlock Φ k 1,
      by simp [List.append_assoc], by simp [padBlock_length], by simp [padBlock_length]⟩

theorem bitRank_prev_self {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (v : Fin Φ.qprefix.length)
    {b : ℕ} (h2 : 2 ≤ b) (hlt : b < bitLen Φ v) :
    bitV Φ k v (b - 1) (by omega) ∈ qbfPref Φ k (bitV Φ k v b hlt) ∧
    qbfRank Φ hk (bitV Φ k v b hlt) (bitV Φ k v (b - 1) (by omega)) + k ≤
      qbfRank Φ hk (bitV Φ k v b hlt) (bitV Φ k v b hlt) := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  by_cases hlast : b = bitLen Φ v - 1
  · subst hlast
    have hpref : qbfPref Φ k (bitV Φ k v (bitLen Φ v - 1) hlt) =
        (portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0) ++
          bitV Φ k v (bitLen Φ v - 2) (by omega) ::
          (bitV Φ k v 0 (by omega) :: padBlock Φ k 1) := by
      change bitPref Φ k ⟨v, ⟨bitLen Φ v - 1, hlt⟩⟩ = _
      unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      simp [List.append_assoc]
    have hprev : bitV Φ k v (bitLen Φ v - 1 - 1) (by omega) =
        bitV Φ k v (bitLen Φ v - 2) (by omega) := rfl
    rw [hprev]
    refine ⟨by rw [hpref]; simp, qbfRank_gap_self hk hpref ?_⟩
    simp [padBlock_length]; omega
  · obtain ⟨lmid, ltail, heq, _, htail⟩ := bitPref_mid_split (k := k) v h2 (by omega)
    have heq' : qbfPref Φ k (bitV Φ k v b hlt) =
        (bitV Φ k v (b + 1) (by omega) :: lmid) ++ bitV Φ k v (b - 1) (by omega) :: ltail := by
      simpa [List.cons_append] using heq
    exact ⟨by rw [heq']; simp, qbfRank_gap_self hk heq' (by omega)⟩

theorem bitRank_next_vs_prev {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (v : Fin Φ.qprefix.length)
    {i : ℕ} (h1 : 1 ≤ i) (hlt : i + 1 < bitLen Φ v) :
    qbfRank Φ hk (bitV Φ k v i (by omega)) (bitV Φ k v (i + 1) hlt) + k ≤
      qbfRank Φ hk (bitV Φ k v i (by omega)) (bitV Φ k v (i - 1) (by omega)) := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  by_cases hi1 : i = 1
  · subst hi1
    have hpref : qbfPref Φ k (bitV Φ k v 1 (by omega)) =
        [] ++ bitV Φ k v 2 hlt :: padBlock Φ k 0 ++
          bitV Φ k v 0 (by omega) ::
          (padBlock Φ k 1 ++ portVertList Φ k v .f01 0 .c_ ++ padBlock Φ k 2) := by
      change bitPref Φ k ⟨v, ⟨1, by omega⟩⟩ = _
      unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_pos rfl]
      simp [List.append_assoc]
    exact qbfRank_gap_pair hk hpref (by simp [padBlock_length]; omega)
  · obtain ⟨lmid, ltail, heq, hmid, _⟩ := bitPref_mid_split (k := k) v (b := i) (by omega) (by omega)
    have heq' : qbfPref Φ k (bitV Φ k v i (by omega)) =
        [] ++ bitV Φ k v (i + 1) hlt :: lmid ++ bitV Φ k v (i - 1) (by omega) :: ltail := by
      simpa using heq
    exact qbfRank_gap_pair hk heq' (by omega)

/-- Single cascade step on bit `v`: `{b, b - 1}` pairs `(b - 1, b)` and makes `b - 2` single. -/
theorem bit_cascade_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (v : Fin Φ.qprefix.length)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    {b : ℕ} (h2 : 2 ≤ b) (hlt : b < bitLen Φ v)
    (hb : μ.val (bitV Φ k v b hlt) = bitV Φ k v b hlt)
    (hbm1 : μ.val (bitV Φ k v (b - 1) (by omega)) = bitV Φ k v (b - 2) (by omega)) :
    ∃ μ' : Matching (QBFV Φ k),
      KBlockingStep (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      μ'.val (bitV Φ k v b hlt) = bitV Φ k v (b - 1) (by omega) ∧
      μ'.val (bitV Φ k v (b - 1) (by omega)) = bitV Φ k v b hlt ∧
      μ'.val (bitV Φ k v (b - 2) (by omega)) = bitV Φ k v (b - 2) (by omega) ∧
      ∀ x, x ≠ bitV Φ k v b hlt → x ≠ bitV Φ k v (b - 1) (by omega) →
           x ≠ bitV Φ k v (b - 2) (by omega) → μ'.val x = μ.val x := by
  have ⟨hmem, hru⟩ := bitRank_prev_self hk v h2 hlt
  have hrv : qbfRank Φ hk (bitV Φ k v (b - 1) (by omega)) (bitV Φ k v b hlt) + k ≤
      qbfRank Φ hk (bitV Φ k v (b - 1) (by omega)) (bitV Φ k v (b - 2) (by omega)) := by
    have h := bitRank_next_vs_prev hk v (i := b - 1) (by omega) (by omega)
    rw [bitV_congr (show b - 1 + 1 = b by omega), bitV_congr (show b - 1 - 1 = b - 2 by omega)] at h
    exact h
  exact step_transfer hk hacc hb hbm1 (bitV_ne (by omega)) hmem hru hrv

/-- Multi-step cascade from `b0 + 2 * t` down to `b0`: flips consecutive pairs `(b0 + 2j, b0 + 2j + 1)`
into `(b0 + 2j + 1, b0 + 2j + 2)` and moves the single vertex from `b0 + 2 * t` to `b0`. -/
theorem bit_cascade_down {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (v : Fin Φ.qprefix.length)
    (b0 : ℕ) (t : ℕ) (hlt : b0 + 2 * t < bitLen Φ v)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hsing : μ.val (bitV Φ k v (b0 + 2 * t) hlt) = bitV Φ k v (b0 + 2 * t) hlt)
    (hpair : ∀ j (hj : j < t),
      μ.val (bitV Φ k v (b0 + 2 * j + 1) (by omega)) = bitV Φ k v (b0 + 2 * j) (by omega) ∧
      μ.val (bitV Φ k v (b0 + 2 * j) (by omega)) = bitV Φ k v (b0 + 2 * j + 1) (by omega)) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      μ'.val (bitV Φ k v b0 (by omega)) = bitV Φ k v b0 (by omega) ∧
      (∀ j (hj : j < t),
        μ'.val (bitV Φ k v (b0 + 2 * j + 1) (by omega)) = bitV Φ k v (b0 + 2 * j + 2) (by omega) ∧
        μ'.val (bitV Φ k v (b0 + 2 * j + 2) (by omega)) = bitV Φ k v (b0 + 2 * j + 1) (by omega)) ∧
      ∀ x, (∀ m (hm : m ≤ 2 * t), x ≠ bitV Φ k v (b0 + m) (by omega)) → μ'.val x = μ.val x := by
  induction t generalizing μ with
  | zero =>
    refine ⟨μ, Relation.ReflTransGen.refl, hacc, hsing, fun j hj => by omega, ?_⟩
    intro x _; rfl
  | succ t ih =>
    have hb2 : 2 ≤ b0 + 2 * (t + 1) := by omega
    have hbm1 : μ.val (bitV Φ k v (b0 + 2 * (t + 1) - 1) (by omega)) =
        bitV Φ k v (b0 + 2 * (t + 1) - 2) (by omega) := by
      have hp := (hpair t (by omega)).1
      rw [bitV_congr (show b0 + 2 * t + 1 = b0 + 2 * (t + 1) - 1 by omega),
          bitV_congr (show b0 + 2 * t = b0 + 2 * (t + 1) - 2 by omega)] at hp
      exact hp
    obtain ⟨μ1, hstep, hacc1, h1a, h1b, h1c, h1eq⟩ :=
      bit_cascade_step hk v hacc hb2 hlt hsing hbm1
    have hsing1 : μ1.val (bitV Φ k v (b0 + 2 * t) (by omega)) =
        bitV Φ k v (b0 + 2 * t) (by omega) := by
      rw [bitV_congr (show b0 + 2 * (t + 1) - 2 = b0 + 2 * t by omega)] at h1c
      exact h1c
    have hpair1 : ∀ j (hj : j < t),
        μ1.val (bitV Φ k v (b0 + 2 * j + 1) (by omega)) = bitV Φ k v (b0 + 2 * j) (by omega) ∧
        μ1.val (bitV Φ k v (b0 + 2 * j) (by omega)) = bitV Φ k v (b0 + 2 * j + 1) (by omega) := by
      intro j hj
      rw [h1eq _ (bitV_ne (by omega)) (bitV_ne (by omega)) (bitV_ne (by omega)),
          h1eq _ (bitV_ne (by omega)) (bitV_ne (by omega)) (bitV_ne (by omega))]
      exact hpair j (by omega)
    obtain ⟨μ2, hreach2, hacc2, hsing2, hpair2, h2eq⟩ :=
      ih (by omega) hacc1 hsing1 hpair1
    refine ⟨μ2, Relation.ReflTransGen.head hstep hreach2, hacc2, hsing2, ?_, ?_⟩
    · intro j hj
      by_cases hjt : j < t
      · exact hpair2 j hjt
      · have hjeq : j = t := by omega
        subst j
        rw [h2eq _ (fun m hm => bitV_ne (by omega)), h2eq _ (fun m hm => bitV_ne (by omega))]
        constructor
        · rw [bitV_congr (hj := by omega) (show b0 + 2 * (t + 1) - 1 = b0 + 2 * t + 1 by omega),
              bitV_congr (hj := by omega) (show b0 + 2 * (t + 1) = b0 + 2 * t + 2 by omega)] at h1b
          exact h1b
        · rw [bitV_congr (hj := by omega) (show b0 + 2 * (t + 1) = b0 + 2 * t + 2 by omega),
              bitV_congr (hj := by omega) (show b0 + 2 * (t + 1) - 1 = b0 + 2 * t + 1 by omega)] at h1a
          exact h1a
    · intro x hx
      rw [h2eq x (fun m hm => hx m (by omega))]
      refine h1eq x (hx (2 * (t + 1)) (by omega)) ?_ ?_
      · rw [bitV_congr (show b0 + 2 * (t + 1) - 1 = b0 + (2 * t + 1) by omega)]
        exact hx (2 * t + 1) (by omega)
      · rw [bitV_congr (show b0 + 2 * (t + 1) - 2 = b0 + 2 * t by omega)]
        exact hx (2 * t) (by omega)
/-- Given `Port` after `in` steals `tv` and any bit cascade has made `tu` single, executes the
remaining 13 steps `{tu, c_}, {h, e}, {q, s}, {x, inp}, {tv, tu}, {c_, h}, {e, d}, {out, ret},
{m_cal, caller}, {ent, d}, {e, q}, {s, ent}, {d, out}` to close `(tv, tu)`, restore `Port` to
`portRest`, match `(caller, m_cal)`, and leave `ret` single. -/
theorem port_tail_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {caller ret tv tu m_cal : QBFV Φ k} {lift : PortV → QBFV Φ k}
    (hinj : Function.Injective lift)
    (hpref : ∀ pv, qbfPref Φ k (lift pv) = portPref Φ k caller ret tv tu lift pv)
    (hcal_ne : ∀ pv, lift pv ≠ caller) (hret_ne : ∀ pv, lift pv ≠ ret)
    (hm_ne : ∀ pv, lift pv ≠ m_cal) (htv_ne : ∀ pv, lift pv ≠ tv) (htu_ne : ∀ pv, lift pv ≠ tu)
    (hcr : caller ≠ ret) (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal)
    (htvu : tv ≠ tu) (htvc : tv ≠ caller) (htvr : tv ≠ ret) (htvm : tv ≠ m_cal)
    (htuc : tu ≠ caller) (htur : tu ≠ ret) (htum : tu ≠ m_cal)
    (htu_c : lift .c_ ∈ qbfPref Φ k tu ∧ qbfRank Φ hk tu (lift .c_) + k ≤ qbfRank Φ hk tu tu)
    (htv_tu : tu ∈ qbfPref Φ k tv ∧ qbfRank Φ hk tv tu + k ≤ qbfRank Φ hk tv tv)
    (htu_tv : qbfRank Φ hk tu tv + k ≤ qbfRank Φ hk tu (lift .c_))
    (hret_steal : lift .out ∈ qbfPref Φ k ret ∧ qbfRank Φ hk ret (lift .out) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift .ent))
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (h_cal : μ.val caller = lift .ent)
    (h_s : μ.val (lift .s) = lift .x)
    (h_inp : μ.val (lift .inp) = tv)
    (h_tu : μ.val tu = tu)
    (h_c : μ.val (lift .c_) = lift .h)
    (h_e : μ.val (lift .e) = lift .q)
    (h_d : μ.val (lift .d) = lift .out)
    (h_ret : μ.val ret = m_cal)
    (h_tin : ∀ t, μ.val (lift (.tin t)) = lift (.tin (sinkRest t)))
    (h_tq : ∀ t, μ.val (lift (.tq t)) = lift (.tq (sinkRest t))) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      (∀ pv, μ'.val (lift pv) = lift (portRest pv)) ∧
      μ'.val tv = tu ∧ μ'.val tu = tv ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → x ≠ tv → x ≠ tu →
           (∀ pv, x ≠ lift pv) → μ'.val x = μ.val x := by
  have pne : ∀ {a b : PortV}, a ≠ b → lift a ≠ lift b := fun h e => h (hinj e)
  -- Step 1: {tu, c_} (frees h)
  have hrc : qbfRank Φ hk (lift .c_) tu + k ≤ qbfRank Φ hk (lift .c_) (lift .h) := by
    have heq : qbfPref Φ k (lift .c_) = [] ++ tu :: padBlock Φ k 0 ++ lift .h :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_tu, m1_c, m1_h, eq1⟩ :=
    step_transfer hk hacc h_tu h_c (pne (by decide)) htu_c.1 htu_c.2 hrc
  -- Step 2: {h, e} (frees q)
  have h1_e : μ1.val (lift .e) = lift .q := by
    rw [eq1 _ (htu_ne _) (pne (by decide)) (pne (by decide))]; exact h_e
  have hr_he : lift .e ∈ qbfPref Φ k (lift .h) ∧
      qbfRank Φ hk (lift .h) (lift .e) + k ≤ qbfRank Φ hk (lift .h) (lift .h) := by
    have heq : qbfPref Φ k (lift .h) = ([lift .c_] ++ padBlock Φ k 0) ++ lift .e :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_eh : qbfRank Φ hk (lift .e) (lift .h) + k ≤ qbfRank Φ hk (lift .e) (lift .q) := by
    have heq : qbfPref Φ k (lift .e) = [] ++ lift .h :: padBlock Φ k 0 ++
        lift .q :: (lift .d :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ2, st2, acc2, m2_h, m2_e, m2_q, eq2⟩ :=
    step_transfer hk acc1 m1_h h1_e (pne (by decide)) hr_he.1 hr_he.2 hr_eh
  -- Step 3: {q, s} (frees x)
  have h2_s : μ2.val (lift .s) = lift .x := by
    rw [eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq1 _ (htu_ne _) (pne (by decide)) (pne (by decide))]; exact h_s
  have hr_qs : lift .s ∈ qbfPref Φ k (lift .q) ∧
      qbfRank Φ hk (lift .q) (lift .s) + k ≤ qbfRank Φ hk (lift .q) (lift .q) := by
    have heq : qbfPref Φ k (lift .q) = ([lift .e] ++ padBlock Φ k 0) ++
        lift .s :: (lift (.tq .d) :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_sq : qbfRank Φ hk (lift .s) (lift .q) + k ≤ qbfRank Φ hk (lift .s) (lift .x) := by
    have heq : qbfPref Φ k (lift .s) = [] ++ lift .q :: (padBlock0m1 Φ k ++ [lift .ent]) ++
        lift .x :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock0m1]; omega)
  obtain ⟨μ3, st3, acc3, m3_q, m3_s, m3_x, eq3⟩ :=
    step_transfer hk acc2 m2_q h2_s (pne (by decide)) hr_qs.1 hr_qs.2 hr_sq
  -- Step 4: {x, inp} (frees tv)
  have h3_inp : μ3.val (lift .inp) = tv := by
    rw [eq3 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq1 _ (htu_ne _) (pne (by decide)) (pne (by decide))]; exact h_inp
  have hr_xin : lift .inp ∈ qbfPref Φ k (lift .x) ∧
      qbfRank Φ hk (lift .x) (lift .inp) + k ≤ qbfRank Φ hk (lift .x) (lift .x) := by
    have heq : qbfPref Φ k (lift .x) = ([lift .s] ++ padBlock Φ k 0) ++ lift .inp :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_inx : qbfRank Φ hk (lift .inp) (lift .x) + k ≤ qbfRank Φ hk (lift .inp) tv := by
    have heq : qbfPref Φ k (lift .inp) = [] ++ lift .x :: padBlock Φ k 0 ++
        tv :: (lift (.tin .d) :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ4, st4, acc4, m4_x, m4_inp, m4_tv, eq4⟩ :=
    step_transfer hk acc3 m3_x h3_inp (htv_ne _).symm hr_xin.1 hr_xin.2 hr_inx
  -- Step 5: {tv, tu} (frees c_)
  have h4_tu : μ4.val tu = lift .c_ := by
    rw [eq4 _ (htu_ne _).symm (htu_ne _).symm htvu.symm,
        eq3 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm,
        eq2 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm]; exact m1_tu
  obtain ⟨μ5, st5, acc5, m5_tv, m5_tu, m5_c, eq5⟩ :=
    step_transfer hk acc4 m4_tv h4_tu (htu_ne _) htv_tu.1 htv_tu.2 htu_tv
  -- Step 6: {c_, h} (frees e)
  have h5_h : μ5.val (lift .h) = lift .e := by
    rw [eq5 _ (htv_ne _) (htu_ne _) (pne (by decide)),
        eq4 _ (pne (by decide)) (pne (by decide)) (htv_ne _),
        eq3 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m2_h
  have hr_ch : lift .h ∈ qbfPref Φ k (lift .c_) ∧
      qbfRank Φ hk (lift .c_) (lift .h) + k ≤ qbfRank Φ hk (lift .c_) (lift .c_) := by
    have heq : qbfPref Φ k (lift .c_) = ([tu] ++ padBlock Φ k 0) ++ lift .h :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_hc : qbfRank Φ hk (lift .h) (lift .c_) + k ≤ qbfRank Φ hk (lift .h) (lift .e) := by
    have heq : qbfPref Φ k (lift .h) = [] ++ lift .c_ :: padBlock Φ k 0 ++ lift .e :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ6, st6, acc6, m6_c, m6_h, m6_e, eq6⟩ :=
    step_transfer hk acc5 m5_c h5_h (pne (by decide)) hr_ch.1 hr_ch.2 hr_hc
  -- Step 7: {e, d} (frees out)
  have h6_d : μ6.val (lift .d) = lift .out := by
    rw [eq6 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq5 _ (htv_ne _) (htu_ne _) (pne (by decide)),
        eq4 _ (pne (by decide)) (pne (by decide)) (htv_ne _),
        eq3 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq1 _ (htu_ne _) (pne (by decide)) (pne (by decide))]; exact h_d
  have hr_ed : lift .d ∈ qbfPref Φ k (lift .e) ∧
      qbfRank Φ hk (lift .e) (lift .d) + k ≤ qbfRank Φ hk (lift .e) (lift .e) := by
    have heq : qbfPref Φ k (lift .e) = ([lift .h] ++ padBlock Φ k 0 ++ [lift .q]) ++
        lift .d :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_de : qbfRank Φ hk (lift .d) (lift .e) + k ≤ qbfRank Φ hk (lift .d) (lift .out) := by
    have heq : qbfPref Φ k (lift .d) = ([lift .ent] ++ padBlock Φ k 0) ++
        lift .e :: padBlock Φ k 1 ++ lift .out :: padBlock Φ k 2 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ7, st7, acc7, m7_e, m7_d, m7_out, eq7⟩ :=
    step_transfer hk acc6 m6_e h6_d (pne (by decide)) hr_ed.1 hr_ed.2 hr_de
  -- Step 8: {out, ret} (frees m_cal)
  have h7_ret : μ7.val ret = m_cal := by
    rw [eq7 _ (hret_ne _).symm (hret_ne _).symm (hret_ne _).symm,
        eq6 _ (hret_ne _).symm (hret_ne _).symm (hret_ne _).symm,
        eq5 _ htvr.symm htur.symm (hret_ne _).symm,
        eq4 _ (hret_ne _).symm (hret_ne _).symm htvr.symm,
        eq3 _ (hret_ne _).symm (hret_ne _).symm (hret_ne _).symm,
        eq2 _ (hret_ne _).symm (hret_ne _).symm (hret_ne _).symm,
        eq1 _ htur.symm (hret_ne _).symm (hret_ne _).symm]; exact h_ret
  have hr_or : ret ∈ qbfPref Φ k (lift .out) ∧
      qbfRank Φ hk (lift .out) ret + k ≤ qbfRank Φ hk (lift .out) (lift .out) := by
    have heq : qbfPref Φ k (lift .out) = ([lift .d] ++ padBlock Φ k 0) ++ ret :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  obtain ⟨μ8, st8, acc8, m8_out, m8_ret, m8_m, eq8⟩ :=
    step_transfer hk acc7 m7_out h7_ret hrm.symm hr_or.1 hr_or.2 hret_steal.2
  -- Step 9: {m_cal, caller} (frees ent)
  have h8_cal : μ8.val caller = lift .ent := by
    rw [eq8 _ (hcal_ne _).symm hcr hcm,
        eq7 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq6 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq5 _ htvc.symm htuc.symm (hcal_ne _).symm,
        eq4 _ (hcal_ne _).symm (hcal_ne _).symm htvc.symm,
        eq3 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq2 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq1 _ htuc.symm (hcal_ne _).symm (hcal_ne _).symm]; exact h_cal
  obtain ⟨μ9, st9, acc9, m9_m, m9_cal, m9_ent, eq9⟩ :=
    step_transfer hk acc8 m8_m h8_cal (hcal_ne _) hhand.1 hhand.2.1 hhand.2.2
  -- Step 10: {ent, d} (frees e)
  have h9_d : μ9.val (lift .d) = lift .e := by
    rw [eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
        eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _)]; exact m7_d
  have hr_entd : lift .d ∈ qbfPref Φ k (lift .ent) ∧
      qbfRank Φ hk (lift .ent) (lift .d) + k ≤ qbfRank Φ hk (lift .ent) (lift .ent) := by
    have heq : qbfPref Φ k (lift .ent) = ([caller] ++ padBlock Φ k 0 ++ [lift .s] ++ padBlock Φ k 1) ++
        lift .d :: padBlock Φ k 2 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_dent : qbfRank Φ hk (lift .d) (lift .ent) + k ≤ qbfRank Φ hk (lift .d) (lift .e) := by
    have heq : qbfPref Φ k (lift .d) = [] ++ lift .ent :: padBlock Φ k 0 ++
        lift .e :: (padBlock Φ k 1 ++ lift .out :: padBlock Φ k 2) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ10, st10, acc10, m10_ent, m10_d, m10_e, eq10⟩ :=
    step_transfer hk acc9 m9_ent h9_d (pne (by decide)) hr_entd.1 hr_entd.2 hr_dent
  -- Step 11: {e, q} (frees s)
  have h10_q : μ10.val (lift .q) = lift .s := by
    rw [eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
        eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _),
        eq7 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq6 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq5 _ (htv_ne _) (htu_ne _) (pne (by decide)),
        eq4 _ (pne (by decide)) (pne (by decide)) (htv_ne _)]; exact m3_q
  have hr_eq : lift .q ∈ qbfPref Φ k (lift .e) ∧
      qbfRank Φ hk (lift .e) (lift .q) + k ≤ qbfRank Φ hk (lift .e) (lift .e) := by
    have heq : qbfPref Φ k (lift .e) = ([lift .h] ++ padBlock Φ k 0) ++
        lift .q :: (lift .d :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_qe : qbfRank Φ hk (lift .q) (lift .e) + k ≤ qbfRank Φ hk (lift .q) (lift .s) := by
    have heq : qbfPref Φ k (lift .q) = [] ++ lift .e :: padBlock Φ k 0 ++
        lift .s :: (lift (.tq .d) :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ11, st11, acc11, m11_e, m11_q, m11_s, eq11⟩ :=
    step_transfer hk acc10 m10_e h10_q (pne (by decide)) hr_eq.1 hr_eq.2 hr_qe
  -- Step 12: {s, ent} (frees d)
  have h11_ent : μ11.val (lift .ent) = lift .d := by
    rw [eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m10_ent
  have hr_sent : lift .ent ∈ qbfPref Φ k (lift .s) ∧
      qbfRank Φ hk (lift .s) (lift .ent) + k ≤ qbfRank Φ hk (lift .s) (lift .s) := by
    have heq : qbfPref Φ k (lift .s) = ([lift .q] ++ padBlock0m1 Φ k) ++
        lift .ent :: (lift .x :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_ents : qbfRank Φ hk (lift .ent) (lift .s) + k ≤ qbfRank Φ hk (lift .ent) (lift .d) := by
    have heq : qbfPref Φ k (lift .ent) = ([caller] ++ padBlock Φ k 0) ++
        lift .s :: padBlock Φ k 1 ++ lift .d :: padBlock Φ k 2 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ12, st12, acc12, m12_s, m12_ent, m12_d, eq12⟩ :=
    step_transfer hk acc11 m11_s h11_ent (pne (by decide)) hr_sent.1 hr_sent.2 hr_ents
  -- Step 13: {d, out} (frees ret)
  have h12_out : μ12.val (lift .out) = ret := by
    rw [eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
        eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide))]; exact m8_out
  have hr_dout : lift .out ∈ qbfPref Φ k (lift .d) ∧
      qbfRank Φ hk (lift .d) (lift .out) + k ≤ qbfRank Φ hk (lift .d) (lift .d) := by
    have heq : qbfPref Φ k (lift .d) = ([lift .ent] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1) ++
        lift .out :: padBlock Φ k 2 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_outd : qbfRank Φ hk (lift .out) (lift .d) + k ≤ qbfRank Φ hk (lift .out) ret := by
    have heq : qbfPref Φ k (lift .out) = [] ++ lift .d :: padBlock Φ k 0 ++ ret :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ13, st13, acc13, m13_d, m13_out, m13_ret, eq13⟩ :=
    step_transfer hk acc12 m12_d h12_out (hret_ne _).symm hr_dout.1 hr_dout.2 hr_outd
  have hreach : KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ13 :=
    Relation.ReflTransGen.head st1 <| Relation.ReflTransGen.head st2 <|
    Relation.ReflTransGen.head st3 <| Relation.ReflTransGen.head st4 <|
    Relation.ReflTransGen.head st5 <| Relation.ReflTransGen.head st6 <|
    Relation.ReflTransGen.head st7 <| Relation.ReflTransGen.head st8 <|
    Relation.ReflTransGen.head st9 <| Relation.ReflTransGen.head st10 <|
    Relation.ReflTransGen.head st11 <| Relation.ReflTransGen.head st12 <|
    Relation.ReflTransGen.single st13
  refine ⟨μ13, hreach, acc13, ?_, ?_, ?_, ?_, ?_, m13_ret, ?_⟩
  · intro pv; cases pv with
    | ent => rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _)]; exact m12_ent
    | s => rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _)]; exact m12_s
    | x =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
          eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq6 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq5 _ (htv_ne _) (htu_ne _) (pne (by decide))]; exact m4_x
    | inp =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
          eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq6 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq5 _ (htv_ne _) (htu_ne _) (pne (by decide))]; exact m4_inp
    | h =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
          eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m6_h
    | c_ =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq11 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq10 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by decide)),
          eq8 _ (pne (by decide)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m6_c
    | e =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m11_e
    | q =>
      rw [eq13 _ (pne (by decide)) (pne (by decide)) (hret_ne _),
          eq12 _ (pne (by decide)) (pne (by decide)) (pne (by decide))]; exact m11_q
    | d => exact m13_d
    | out => exact m13_out
    | tin t =>
      rw [eq13 _ (pne (by simp)) (pne (by simp)) (hret_ne _),
          eq12 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq11 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq10 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by simp)),
          eq8 _ (pne (by simp)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq6 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq5 _ (htv_ne _) (htu_ne _) (pne (by simp)),
          eq4 _ (pne (by simp)) (pne (by simp)) (htv_ne _),
          eq3 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq2 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq1 _ (htu_ne _) (pne (by simp)) (pne (by simp))]; exact h_tin t
    | tq t =>
      rw [eq13 _ (pne (by simp)) (pne (by simp)) (hret_ne _),
          eq12 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq11 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq10 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq9 _ (hm_ne _) (hcal_ne _) (pne (by simp)),
          eq8 _ (pne (by simp)) (hret_ne _) (hm_ne _),
          eq7 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq6 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq5 _ (htv_ne _) (htu_ne _) (pne (by simp)),
          eq4 _ (pne (by simp)) (pne (by simp)) (htv_ne _),
          eq3 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq2 _ (pne (by simp)) (pne (by simp)) (pne (by simp)),
          eq1 _ (htu_ne _) (pne (by simp)) (pne (by simp))]; exact h_tq t
  · rw [eq13 _ (htv_ne _).symm (htv_ne _).symm htvr,
        eq12 _ (htv_ne _).symm (htv_ne _).symm (htv_ne _).symm,
        eq11 _ (htv_ne _).symm (htv_ne _).symm (htv_ne _).symm,
        eq10 _ (htv_ne _).symm (htv_ne _).symm (htv_ne _).symm,
        eq9 _ htvm htvc (htv_ne _).symm,
        eq8 _ (htv_ne _).symm htvr htvm,
        eq7 _ (htv_ne _).symm (htv_ne _).symm (htv_ne _).symm,
        eq6 _ (htv_ne _).symm (htv_ne _).symm (htv_ne _).symm]; exact m5_tv
  · rw [eq13 _ (htu_ne _).symm (htu_ne _).symm htur,
        eq12 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm,
        eq11 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm,
        eq10 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm,
        eq9 _ htum htuc (htu_ne _).symm,
        eq8 _ (htu_ne _).symm htur htum,
        eq7 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm,
        eq6 _ (htu_ne _).symm (htu_ne _).symm (htu_ne _).symm]; exact m5_tu
  · rw [eq13 _ (hcal_ne _).symm (hcal_ne _).symm hcr,
        eq12 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq11 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm,
        eq10 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm]; exact m9_cal
  · rw [eq13 _ (hm_ne _).symm (hm_ne _).symm hrm.symm,
        eq12 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq11 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq10 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm]; exact m9_m
  · intro x hxc hxr hxm hxtv hxtu hxl
    rw [eq13 x (hxl _) (hxl _) hxr,
        eq12 x (hxl _) (hxl _) (hxl _),
        eq11 x (hxl _) (hxl _) (hxl _),
        eq10 x (hxl _) (hxl _) (hxl _),
        eq9 x hxm hxc (hxl _),
        eq8 x (hxl _) hxr hxm,
        eq7 x (hxl _) (hxl _) (hxl _),
        eq6 x (hxl _) (hxl _) (hxl _),
        eq5 x hxtv hxtu (hxl _),
        eq4 x (hxl _) (hxl _) hxtv,
        eq3 x (hxl _) (hxl _) (hxl _),
        eq2 x (hxl _) (hxl _) (hxl _),
        eq1 x hxtu (hxl _) (hxl _)]
/-- Side condition for a port operation to succeed on initial bit value `b0`. -/
def portBitOk (kind : PortKind) (b0 : Bool) : Prop :=
  match kind with | .r0 => b0 = false | .r1 => b0 = true | _ => True

theorem bitMatch0_ne_self (Φ : QBF) (v : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v)) :
    bitMatch0 Φ v idx ≠ idx := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hlt := idx.isLt
  intro h; have hv := congrArg Fin.val h
  unfold bitMatch0 at hv
  by_cases h0 : idx.val = 0
  · rw [dif_pos h0] at hv; dsimp only at hv; omega
  · rw [dif_neg h0] at hv
    by_cases h1 : idx.val = bitLen Φ v - 1
    · rw [dif_pos h1] at hv; dsimp only at hv; omega
    · rw [dif_neg h1] at hv
      by_cases h2 : idx.val % 2 = 1
      · rw [dif_pos h2] at hv; dsimp only at hv; omega
      · rw [dif_neg h2] at hv; dsimp only at hv; omega

theorem bitMatch1_ne_self (Φ : QBF) (v : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v)) :
    bitMatch1 Φ v idx ≠ idx := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hlt := idx.isLt
  intro h; have hv := congrArg Fin.val h
  unfold bitMatch1 at hv
  by_cases h0 : idx.val % 2 = 0
  · rw [dif_pos h0] at hv; dsimp only at hv; omega
  · rw [dif_neg h0] at hv; dsimp only at hv; omega

/-- Bit-side rank facts for a port `(v, kind, s)` embedded in `compileProg Φ`:
(1) `tv` prefers `inp` over its initial partner (`oldPartner`) by at least `k`;
(2) `tu` accepts `c_` from single;
(3) `tv` accepts `tu` from single;
(4) `tu` prefers `tv` over `c_` by at least `k`. -/
theorem port_bit_ranks {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ}
    {g : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some g)
    (b0 : Bool)
    (hok : portBitOk kind b0) :
    let tvIdx : Fin (bitLen Φ v) :=
      ⟨portTvNat (numReads Φ v) kind s % bitLen Φ v, Nat.mod_lt _ (by simp [bitLen])⟩
    let oldIdx : Fin (bitLen Φ v) :=
      if b0 then bitMatch1 Φ v tvIdx else bitMatch0 Φ v tvIdx
    let tv : QBFV Φ k := portTv Φ k v kind s
    let tu : QBFV Φ k := portTu Φ k v kind s
    tv ≠ tu ∧
    qbfRank Φ hk tv (.inl (.mod (g .inp))) + k ≤ qbfRank Φ hk tv (.inl (.bit ⟨v, oldIdx⟩)) ∧
    (.inl (.mod (g .c_)) ∈ qbfPref Φ k tu ∧
      qbfRank Φ hk tu (.inl (.mod (g .c_))) + k ≤ qbfRank Φ hk tu tu) ∧
    (tu ∈ qbfPref Φ k tv ∧ qbfRank Φ hk tv tu + k ≤ qbfRank Φ hk tv tv) ∧
    qbfRank Φ hk tu tv + k ≤ qbfRank Φ hk tu (.inl (.mod (g .c_))) := by
  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
  have hL : 6 ≤ bitLen Φ v := by omega
  cases kind with
  | r0 =>
    dsimp only [portBitOk] at hok; subst hok
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v false s hf
    have htv_eq : (4 * s + 4) % bitLen Φ v = 4 * s + 4 := Nat.mod_eq_of_lt (by omega)
    have htu_eq : (4 * s + 3) % bitLen Φ v = 4 * s + 3 := Nat.mod_eq_of_lt (by omega)
    have htv_pref : qbfPref Φ k (portTv Φ k v .r0 s) =
        [bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0 ++
        [.inl (.mod (g .inp))] ++ padBlock Φ k 1 ++
        [bitV Φ k v (4 * s + 3) (by omega)] ++ padBlock Φ k 2 := by
      change bitPref Φ k ⟨v, ⟨(4 * s + 4) % bitLen Φ v, _⟩⟩ = _
      simp only [htv_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 4 - 3 = 4 * s + 1 := by omega
      have hdiv : (4 * s + 1) / 4 = s := by omega
      have hmod : (4 * s + 1) % 4 = 1 := by omega
      rw [dif_pos (by omega)]
      simp [hsub, hdiv, hmod, hpol, portVertList, hf]
    have htu_pref : qbfPref Φ k (portTu Φ k v .r0 s) =
        [bitV Φ k v (4 * s + 4) (by omega)] ++ padBlock Φ k 0 ++
        [bitV Φ k v (4 * s + 2) (by omega)] ++ [.inl (.mod (g .c_))] ++ padBlock Φ k 1 := by
      change bitPref Φ k ⟨v, ⟨(4 * s + 3) % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 3 - 3 = 4 * s := by omega
      have hdiv : (4 * s) / 4 = s := by omega
      have hmod : (4 * s) % 4 = 0 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, Bool.false_eq_true, ↓reduceIte,
        and_self, true_or, portVertList, hf]
      rfl
    have htu_val : portTu Φ k v .r0 s = bitV Φ k v (4 * s + 3) (by omega) := by
      simp only [portTu, portTuNat, htu_eq]
    have htv_val : portTv Φ k v .r0 s = bitV Φ k v (4 * s + 4) (by omega) := by
      simp only [portTv, portTvNat, htv_eq]
    have hold : bitMatch0 Φ v ⟨(4 * s + 4) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
        ⟨4 * s + 3, by omega⟩ := by
      ext; simp only [bitMatch0, htv_eq]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; rfl
    dsimp only [portTvNat, portTuNat, Bool.false_eq_true, ↓reduceIte]
    rw [hold]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htv_val, htu_val]; exact bitV_ne (by omega)
    · have h1 : qbfPref Φ k (portTv Φ k v .r0 s) =
          ([bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0) ++
          .inl (.mod (g .inp)) :: padBlock Φ k 1 ++
          bitV Φ k v (4 * s + 3) (by omega) :: padBlock Φ k 2 := by
        simpa [List.append_assoc] using htv_pref
      exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
    · have h2 : qbfPref Φ k (portTu Φ k v .r0 s) =
          ([bitV Φ k v (4 * s + 4) (by omega)] ++ padBlock Φ k 0 ++
            [bitV Φ k v (4 * s + 2) (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 1 := by
        simpa [List.append_assoc] using htu_pref
      exact ⟨by rw [h2]; simp, qbfRank_gap_self hk h2 (by simp [padBlock_length]; omega)⟩
    · have h3 : qbfPref Φ k (portTv Φ k v .r0 s) =
          ([bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0 ++
            [.inl (.mod (g .inp))] ++ padBlock Φ k 1) ++
          portTu Φ k v .r0 s :: padBlock Φ k 2 := by
        rw [htu_val]; simpa [List.append_assoc] using htv_pref
      exact ⟨by rw [h3]; simp, qbfRank_gap_self hk h3 (by simp [padBlock_length]; omega)⟩
    · have h4 : qbfPref Φ k (portTu Φ k v .r0 s) =
          [] ++ portTv Φ k v .r0 s :: (padBlock Φ k 0 ++ [bitV Φ k v (4 * s + 2) (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 1 := by
        rw [htv_val]; simpa [List.append_assoc] using htu_pref
      exact qbfRank_gap_pair hk h4 (by simp [padBlock_length]; omega)
  | r1 =>
    dsimp only [portBitOk] at hok; subst hok
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v true s hf
    have htv_eq : (4 * s + 5) % bitLen Φ v = 4 * s + 5 := Nat.mod_eq_of_lt (by omega)
    have htu_eq : (4 * s + 4) % bitLen Φ v = 4 * s + 4 := Nat.mod_eq_of_lt (by omega)
    have htv_pref : qbfPref Φ k (portTv Φ k v .r1 s) =
        [bitV Φ k v (4 * s + 6) (by omega)] ++ padBlock Φ k 0 ++
        [.inl (.mod (g .inp))] ++ padBlock Φ k 1 ++
        [bitV Φ k v (4 * s + 4) (by omega)] ++ padBlock Φ k 2 := by
      change bitPref Φ k ⟨v, ⟨(4 * s + 5) % bitLen Φ v, _⟩⟩ = _
      simp only [htv_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 5 - 3 = 4 * s + 2 := by omega
      have hdiv : (4 * s + 2) / 4 = s := by omega
      have hmod : (4 * s + 2) % 4 = 2 := by omega
      rw [dif_pos (by omega)]
      simp [hsub, hdiv, hmod, hpol, portVertList, hf]
    have htu_pref : qbfPref Φ k (portTu Φ k v .r1 s) =
        [bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0 ++
        [bitV Φ k v (4 * s + 3) (by omega)] ++ [.inl (.mod (g .c_))] ++ padBlock Φ k 1 := by
      change bitPref Φ k ⟨v, ⟨(4 * s + 4) % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 4 - 3 = 4 * s + 1 := by omega
      have hdiv : (4 * s + 1) / 4 = s := by omega
      have hmod : (4 * s + 1) % 4 = 1 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, ↓reduceIte,
        and_self, or_true, portVertList, hf]
      rfl
    have htu_val : portTu Φ k v .r1 s = bitV Φ k v (4 * s + 4) (by omega) := by
      simp only [portTu, portTuNat, htu_eq]
    have htv_val : portTv Φ k v .r1 s = bitV Φ k v (4 * s + 5) (by omega) := by
      simp only [portTv, portTvNat, htv_eq]
    have hold : bitMatch1 Φ v ⟨(4 * s + 5) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
        ⟨4 * s + 4, by omega⟩ := by
      ext; simp only [bitMatch1, htv_eq]
      rw [dif_neg (by omega)]; rfl
    dsimp only [portTvNat, portTuNat, ↓reduceIte]
    rw [hold]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htv_val, htu_val]; exact bitV_ne (by omega)
    · have h1 : qbfPref Φ k (portTv Φ k v .r1 s) =
          ([bitV Φ k v (4 * s + 6) (by omega)] ++ padBlock Φ k 0) ++
          .inl (.mod (g .inp)) :: padBlock Φ k 1 ++
          bitV Φ k v (4 * s + 4) (by omega) :: padBlock Φ k 2 := by
        simpa [List.append_assoc] using htv_pref
      exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
    · have h2 : qbfPref Φ k (portTu Φ k v .r1 s) =
          ([bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0 ++
            [bitV Φ k v (4 * s + 3) (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 1 := by
        simpa [List.append_assoc] using htu_pref
      exact ⟨by rw [h2]; simp, qbfRank_gap_self hk h2 (by simp [padBlock_length]; omega)⟩
    · have h3 : qbfPref Φ k (portTv Φ k v .r1 s) =
          ([bitV Φ k v (4 * s + 6) (by omega)] ++ padBlock Φ k 0 ++
            [.inl (.mod (g .inp))] ++ padBlock Φ k 1) ++
          portTu Φ k v .r1 s :: padBlock Φ k 2 := by
        rw [htu_val]; simpa [List.append_assoc] using htv_pref
      exact ⟨by rw [h3]; simp, qbfRank_gap_self hk h3 (by simp [padBlock_length]; omega)⟩
    · have h4 : qbfPref Φ k (portTu Φ k v .r1 s) =
          [] ++ portTv Φ k v .r1 s :: (padBlock Φ k 0 ++ [bitV Φ k v (4 * s + 3) (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 1 := by
        rw [htv_val]; simpa [List.append_assoc] using htu_pref
      exact qbfRank_gap_pair hk h4 (by simp [padBlock_length]; omega)
  | f01 =>
    have hs0 : s = 0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) s hf
    subst hs0
    have htv_eq : 0 % bitLen Φ v = 0 := Nat.mod_eq_of_lt (by omega)
    have htu_eq : 1 % bitLen Φ v = 1 := Nat.mod_eq_of_lt (by omega)
    have htv_pref : qbfPref Φ k (portTv Φ k v .f01 0) =
        [.inl (.mod (g .inp))] ++ padBlock Φ k 0 ++
        [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1 ++
        [bitV Φ k v 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2 := by
      change bitPref Φ k ⟨v, ⟨0 % bitLen Φ v, _⟩⟩ = _
      simp only [htv_eq]; unfold bitPref; dsimp only; rw [dif_pos rfl]
      simp only [portVertList, hf]
    have htu_pref : qbfPref Φ k (portTu Φ k v .f01 0) =
        [bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++
        [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 ++
        [.inl (.mod (g .c_))] ++ padBlock Φ k 2 := by
      change bitPref Φ k ⟨v, ⟨1 % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_pos rfl]
      simp only [portVertList, hf]
    have htu_val : portTu Φ k v .f01 0 = bitV Φ k v 1 (by omega) := by
      simp only [portTu, portTuNat, htu_eq]
    have htv_val : portTv Φ k v .f01 0 = bitV Φ k v 0 (by omega) := by
      simp only [portTv, portTvNat, htv_eq]
    dsimp only [portTvNat, portTuNat]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htv_val, htu_val]; exact bitV_ne (by omega)
    · cases b0 with
      | false =>
        have hold : bitMatch0 Φ v ⟨0 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
            ⟨bitLen Φ v - 1, by omega⟩ := by
          ext; simp [bitMatch0, htv_eq]
        rw [hold]
        have h1 : qbfPref Φ k (portTv Φ k v .f01 0) =
            [] ++ .inl (.mod (g .inp)) :: padBlock Φ k 0 ++
            bitV Φ k v (bitLen Φ v - 1) (by omega) ::
              (padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++
                portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) := by
          simpa [List.append_assoc] using htv_pref
        exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
      | true =>
        have hold : bitMatch1 Φ v ⟨0 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ = ⟨1, by omega⟩ := by
          ext; simp [bitMatch1, htv_eq, htu_eq]
        rw [hold]
        have h1 : qbfPref Φ k (portTv Φ k v .f01 0) =
            [] ++ .inl (.mod (g .inp)) ::
              (padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1) ++
            bitV Φ k v 1 (by omega) :: (portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) := by
          simpa [List.append_assoc] using htv_pref
        exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
    · have h2 : qbfPref Φ k (portTu Φ k v .f01 0) =
          ([bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++
            [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 2 := by
        simpa [List.append_assoc] using htu_pref
      exact ⟨by rw [h2]; simp, qbfRank_gap_self hk h2 (by simp [padBlock_length]; omega)⟩
    · have h3 : qbfPref Φ k (portTv Φ k v .f01 0) =
          ([.inl (.mod (g .inp))] ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1) ++
          portTu Φ k v .f01 0 :: (portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) := by
        rw [htu_val]; simpa [List.append_assoc] using htv_pref
      exact ⟨by rw [h3]; simp, qbfRank_gap_self hk h3 (by simp [padBlock_length]; omega)⟩
    · have h4 : qbfPref Φ k (portTu Φ k v .f01 0) =
          ([bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0) ++
          portTv Φ k v .f01 0 :: padBlock Φ k 1 ++
          .inl (.mod (g .c_)) :: padBlock Φ k 2 := by
        rw [htv_val]; simpa [List.append_assoc] using htu_pref
      exact qbfRank_gap_pair hk h4 (by simp [padBlock_length]; omega)
  | f10 =>
    have hs0 : s = 0 := findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) s hf
    subst hs0
    have htv_eq : (4 * numReads Φ v + 5) % bitLen Φ v = bitLen Φ v - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have htu_eq : 0 % bitLen Φ v = 0 := Nat.mod_eq_of_lt (by omega)
    have htv_pref : qbfPref Φ k (portTv Φ k v .f10 0) =
        [.inl (.mod (g .inp))] ++ padBlock Φ k 0 ++
        [bitV Φ k v (bitLen Φ v - 2) (by omega), bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 := by
      change bitPref Φ k ⟨v, ⟨(4 * numReads Φ v + 5) % bitLen Φ v, _⟩⟩ = _
      simp only [htv_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      simp only [portVertList, hf]
    have htu_pref : qbfPref Φ k (portTu Φ k v .f10 0) =
        portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
        [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1 ++
        [bitV Φ k v 1 (by omega)] ++ [.inl (.mod (g .c_))] ++ padBlock Φ k 2 := by
      change bitPref Φ k ⟨v, ⟨0 % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only; rw [dif_pos rfl]
      simp only [portVertList, hf]
    have htu_val : portTu Φ k v .f10 0 = bitV Φ k v 0 (by omega) := by
      simp only [portTu, portTuNat, htu_eq]
    have htv_val : portTv Φ k v .f10 0 = bitV Φ k v (bitLen Φ v - 1) (by omega) := by
      simp only [portTv, portTvNat, htv_eq]
    dsimp only [portTvNat, portTuNat]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htv_val, htu_val]; exact bitV_ne (by omega)
    · cases b0 with
      | false =>
        have hold : bitMatch0 Φ v ⟨(4 * numReads Φ v + 5) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
            ⟨0, by omega⟩ := by
          ext; simp [bitMatch0, htv_eq, show bitLen Φ v - 1 ≠ 0 by omega]
        rw [hold]
        have h1 : qbfPref Φ k (portTv Φ k v .f10 0) =
            [] ++ .inl (.mod (g .inp)) :: (padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 2) (by omega)]) ++
            bitV Φ k v 0 (by omega) :: padBlock Φ k 1 := by
          simpa [List.append_assoc] using htv_pref
        exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
      | true =>
        have hold : bitMatch1 Φ v ⟨(4 * numReads Φ v + 5) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
            ⟨bitLen Φ v - 2, by omega⟩ := by
          ext; simp only [bitMatch1, htv_eq]; rw [dif_neg (by omega)]; dsimp; omega
        rw [hold]
        have h1 : qbfPref Φ k (portTv Φ k v .f10 0) =
            [] ++ .inl (.mod (g .inp)) :: padBlock Φ k 0 ++
            bitV Φ k v (bitLen Φ v - 2) (by omega) ::
              (bitV Φ k v 0 (by omega) :: padBlock Φ k 1) := by
          simpa [List.append_assoc] using htv_pref
        exact qbfRank_gap_pair hk h1 (by simp [padBlock_length]; omega)
    · have h2 : qbfPref Φ k (portTu Φ k v .f10 0) =
          (portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1 ++
            [bitV Φ k v 1 (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 2 := by
        simpa [List.append_assoc] using htu_pref
      exact ⟨by rw [h2]; simp, qbfRank_gap_self hk h2 (by simp [padBlock_length]; omega)⟩
    · have h3 : qbfPref Φ k (portTv Φ k v .f10 0) =
          ([.inl (.mod (g .inp))] ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 2) (by omega)]) ++
          portTu Φ k v .f10 0 :: padBlock Φ k 1 := by
        rw [htu_val]; simpa [List.append_assoc] using htv_pref
      exact ⟨by rw [h3]; simp, qbfRank_gap_self hk h3 (by simp [padBlock_length]; omega)⟩
    · have h4 : qbfPref Φ k (portTu Φ k v .f10 0) =
          (portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0) ++
          portTv Φ k v .f10 0 :: (padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)]) ++
          .inl (.mod (g .c_)) :: padBlock Φ k 2 := by
        rw [htv_val]; simpa [List.append_assoc] using htu_pref
      exact qbfRank_gap_pair hk h4 (by simp [padBlock_length]; omega)
/-- Full execution and clean unwinding of a single `Port(v, kind, s)` embedded via `lift`.
Handles all four port kinds (`r0`, `r1`, `f01`, `f10`) including the full bit cascade on flip. -/
theorem port_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ}
    {caller ret m_cal : QBFV Φ k} {lift : PortV → QBFV Φ k}
    (hinj : Function.Injective lift)
    (hpref : ∀ pv, qbfPref Φ k (lift pv) =
      portPref Φ k caller ret (portTv Φ k v kind s) (portTu Φ k v kind s) lift pv)
    (hcal_ne : ∀ pv, lift pv ≠ caller) (hret_ne : ∀ pv, lift pv ≠ ret)
    (hm_ne : ∀ pv, lift pv ≠ m_cal) (hbit_ne : ∀ pv (b : BitV Φ), lift pv ≠ .inl (.bit b))
    (hcr : caller ≠ ret) (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal)
    (hcb : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hrb : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hmb : ∀ b : BitV Φ, m_cal ≠ .inl (.bit b))
    {g : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some g)
    (hg_eq : ∀ pv, lift pv = .inl (.mod (g pv)))
    (hcal_ent : lift .ent ∈ qbfPref Φ k caller ∧
      qbfRank Φ hk caller (lift .ent) + k ≤ qbfRank Φ hk caller caller)
    (hret_steal : lift .out ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift .out) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift .ent))
    {a a' : Fin Φ.qprefix.length → Bool}
    (hsem : ModSucceeds (.port v kind s) a a')
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hquiet : ∀ pv, μ.val (lift pv) = lift (portRest pv))
    (hbits : BitsAt Φ k a μ)
    (h_cal : μ.val caller = caller)
    (h_ret : μ.val ret = m_cal) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      (∀ pv, μ'.val (lift pv) = lift (portRest pv)) ∧
      BitsAt Φ k a' μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ pv, x ≠ lift pv) →
           (∀ idx : Fin (bitLen Φ v), x ≠ .inl (.bit ⟨v, idx⟩)) → μ'.val x = μ.val x := by
  have pne : ∀ {p1 p2 : PortV}, p1 ≠ p2 → lift p1 ≠ lift p2 := fun h e => h (hinj e)
  set tv := portTv Φ k v kind s
  set tu := portTu Φ k v kind s
  set tvIdx : Fin (bitLen Φ v) :=
    ⟨portTvNat (numReads Φ v) kind s % bitLen Φ v, Nat.mod_lt _ (by simp [bitLen])⟩
  set tuIdx : Fin (bitLen Φ v) :=
    ⟨portTuNat kind s % bitLen Φ v, Nat.mod_lt _ (by simp [bitLen])⟩
  set oldIdx : Fin (bitLen Φ v) := if a v then bitMatch1 Φ v tvIdx else bitMatch0 Φ v tvIdx
  have hok : portBitOk kind (a v) := by
    cases kind <;> simp [portBitOk, ModSucceeds] at hsem ⊢
    · exact hsem.1
    · exact hsem.1
  obtain ⟨htvu, htv_inp, htu_c, htv_tu, htu_tv⟩ := port_bit_ranks hk hf (a v) hok
  rw [← hg_eq .inp] at htv_inp
  rw [← hg_eq .c_] at htu_c htu_tv
  -- Step 1: {caller, ent} (frees s)
  have hrent : qbfRank Φ hk (lift .ent) caller + k ≤ qbfRank Φ hk (lift .ent) (lift .s) := by
    have heq : qbfPref Φ k (lift .ent) = [] ++ caller :: padBlock Φ k 0 ++
        lift .s :: (padBlock Φ k 1 ++ lift .d :: padBlock Φ k 2) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_cal, m1_ent, m1_s, eq1⟩ :=
    step_transfer hk hacc h_cal (hquiet .ent) (pne (by decide)) hcal_ent.1 hcal_ent.2 hrent
  -- Step 2: {s, x} (frees inp)
  have h1_x : μ1.val (lift .x) = lift .inp := by
    rw [eq1 _ (hcal_ne _) (pne (by decide)) (pne (by decide))]; exact hquiet .x
  have hr_sx : lift .x ∈ qbfPref Φ k (lift .s) ∧
      qbfRank Φ hk (lift .s) (lift .x) + k ≤ qbfRank Φ hk (lift .s) (lift .s) := by
    have heq : qbfPref Φ k (lift .s) = ([lift .q] ++ padBlock0m1 Φ k ++ [lift .ent]) ++
        lift .x :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr_xs : qbfRank Φ hk (lift .x) (lift .s) + k ≤ qbfRank Φ hk (lift .x) (lift .inp) := by
    have heq : qbfPref Φ k (lift .x) = [] ++ lift .s :: padBlock Φ k 0 ++ lift .inp :: padBlock Φ k 1 := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ2, st2, acc2, m2_s, m2_x, m2_inp, eq2⟩ :=
    step_transfer hk acc1 m1_s h1_x (pne (by decide)) hr_sx.1 hr_sx.2 hr_xs
  -- Step 3: {inp, tv} (frees oldPartner)
  have h2_tv : μ2.val tv = .inl (.bit ⟨v, oldIdx⟩) := by
    change μ2.val (.inl (.bit ⟨v, tvIdx⟩)) = _
    rw [eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
        eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
    exact hbits v tvIdx
  have hr_intv : tv ∈ qbfPref Φ k (lift .inp) ∧
      qbfRank Φ hk (lift .inp) tv + k ≤ qbfRank Φ hk (lift .inp) (lift .inp) := by
    have heq : qbfPref Φ k (lift .inp) = ([lift .x] ++ padBlock Φ k 0) ++
        tv :: (lift (.tin .d) :: padBlock Φ k 1) := by
      rw [hpref]; simp [portPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hold_ne : (Sum.inl (.bit ⟨v, oldIdx⟩) : QBFV Φ k) ≠ tv := by
    intro heq
    have hidx : oldIdx = tvIdx := by
      injection heq with h1; injection h1 with h2; exact eq_of_heq (Sigma.mk.inj h2).2
    cases hav : a v
    · exact bitMatch0_ne_self Φ v tvIdx (by simpa [oldIdx, hav] using hidx)
    · exact bitMatch1_ne_self Φ v tvIdx (by simpa [oldIdx, hav] using hidx)
  obtain ⟨μ3, st3, acc3, m3_inp, m3_tv, m3_old, eq3⟩ :=
    step_transfer hk acc2 m2_inp h2_tv hold_ne hr_intv.1 hr_intv.2 htv_inp
  -- Helper: from any μmid reaching (tu single, port state matching μ3, non-v bits untouched), finish via tail
  have finish_from_tu : ∀ (μmid : Matching (QBFV Φ k)),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ3 μmid →
      IsAcceptable (qbfGraph Φ hk) μmid →
      μmid.val tu = tu →
      (∀ x, (∀ idx : Fin (bitLen Φ v), x ≠ .inl (.bit ⟨v, idx⟩)) → μmid.val x = μ3.val x) →
      (∀ idx : Fin (bitLen Φ v), idx ≠ tvIdx → idx ≠ tuIdx →
        μmid.val (.inl (.bit ⟨v, idx⟩)) =
          .inl (.bit ⟨v, if a' v then bitMatch1 Φ v idx else bitMatch0 Φ v idx⟩)) →
      (∀ w, w ≠ v → a' w = a w) →
      ((if a' v then bitMatch1 Φ v tvIdx else bitMatch0 Φ v tvIdx) = tuIdx ∧
       (if a' v then bitMatch1 Φ v tuIdx else bitMatch0 Φ v tuIdx) = tvIdx) →
      ∃ μ' : Matching (QBFV Φ k),
        KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        (∀ pv, μ'.val (lift pv) = lift (portRest pv)) ∧
        BitsAt Φ k a' μ' ∧
        μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
        ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ pv, x ≠ lift pv) →
             (∀ idx : Fin (bitLen Φ v), x ≠ .inl (.bit ⟨v, idx⟩)) → μ'.val x = μ.val x := by
    intro μmid hrmid accmid hmid_tu hmid_ext hmid_bit ha_other hpair_tvtu
    have hmid_cal : μmid.val caller = lift .ent := by
      rw [hmid_ext _ (fun _ => hcb _), eq3 _ (hcal_ne _).symm (hcb _) (hcb _),
          eq2 _ (hcal_ne _).symm (hcal_ne _).symm (hcal_ne _).symm]; exact m1_cal
    have hmid_s : μmid.val (lift .s) = lift .x := by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by decide)) (hbit_ne _ _) (hbit_ne _ _)]; exact m2_s
    have hmid_inp : μmid.val (lift .inp) = tv := by
      rw [hmid_ext _ (fun _ => hbit_ne _ _)]; exact m3_inp
    have hmid_c : μmid.val (lift .c_) = lift .h := by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by decide)) (hbit_ne _ _) (hbit_ne _ _),
          eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq1 _ (hcal_ne _) (pne (by decide)) (pne (by decide))]; exact hquiet .c_
    have hmid_e : μmid.val (lift .e) = lift .q := by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by decide)) (hbit_ne _ _) (hbit_ne _ _),
          eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq1 _ (hcal_ne _) (pne (by decide)) (pne (by decide))]; exact hquiet .e
    have hmid_d : μmid.val (lift .d) = lift .out := by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by decide)) (hbit_ne _ _) (hbit_ne _ _),
          eq2 _ (pne (by decide)) (pne (by decide)) (pne (by decide)),
          eq1 _ (hcal_ne _) (pne (by decide)) (pne (by decide))]; exact hquiet .d
    have hmid_ret : μmid.val ret = m_cal := by
      rw [hmid_ext _ (fun _ => hrb _), eq3 _ (hret_ne _).symm (hrb _) (hrb _),
          eq2 _ (hret_ne _).symm (hret_ne _).symm (hret_ne _).symm,
          eq1 _ hcr.symm (hret_ne _).symm (hret_ne _).symm]; exact h_ret
    have hmid_tin : ∀ t, μmid.val (lift (.tin t)) = lift (.tin (sinkRest t)) := fun t => by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by simp)) (hbit_ne _ _) (hbit_ne _ _),
          eq2 _ (pne (by simp [portRest])) (pne (by simp)) (pne (by simp)),
          eq1 _ (hcal_ne _) (pne (by simp)) (pne (by simp [portRest]))]; exact hquiet (.tin t)
    have hmid_tq : ∀ t, μmid.val (lift (.tq t)) = lift (.tq (sinkRest t)) := fun t => by
      rw [hmid_ext _ (fun _ => hbit_ne _ _), eq3 _ (pne (by simp)) (hbit_ne _ _) (hbit_ne _ _),
          eq2 _ (pne (by simp [portRest])) (pne (by simp)) (pne (by simp)),
          eq1 _ (hcal_ne _) (pne (by simp)) (pne (by simp [portRest]))]; exact hquiet (.tq t)
    obtain ⟨μfin, hrfin, accfin, hfin_q, hfin_tv, hfin_tu, hfin_cal, hfin_m, hfin_ret, hfin_ext⟩ :=
      port_tail_exec_and_unwind hk hinj hpref hcal_ne hret_ne hm_ne
        (fun pv => hbit_ne pv _) (fun pv => hbit_ne pv _) hcr hcm hrm htvu
        (hcb _).symm (hrb _).symm (hmb _).symm (hcb _).symm (hrb _).symm (hmb _).symm
        htu_c htv_tu htu_tv hret_steal hhand accmid hmid_cal hmid_s hmid_inp hmid_tu
        hmid_c hmid_e hmid_d hmid_ret hmid_tin hmid_tq
    refine ⟨μfin,
      Relation.ReflTransGen.head st1 (Relation.ReflTransGen.head st2
        (Relation.ReflTransGen.head st3 (Relation.ReflTransGen.trans hrmid hrfin))),
      accfin, hfin_q, ?_, hfin_cal, hfin_m, hfin_ret, ?_⟩
    · intro w idx
      by_cases hwv : w = v
      · subst hwv
        by_cases h1 : idx = tvIdx
        · subst h1; rw [hpair_tvtu.1]; exact hfin_tv
        by_cases h2 : idx = tuIdx
        · subst h2; rw [hpair_tvtu.2]; exact hfin_tu
        · rw [hfin_ext _ (hcb _).symm (hrb _).symm (hmb _).symm
              (fun e => h1 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
              (fun e => h2 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
              (fun pv => (hbit_ne pv _).symm)]
          exact hmid_bit idx h1 h2
      · rw [ha_other w hwv]
        have hnotv : ∀ j : Fin (bitLen Φ v), (Sum.inl (.bit ⟨w, idx⟩) : QBFV Φ k) ≠ .inl (.bit ⟨v, j⟩) := by
          intro j e; injection e with e1; injection e1 with e2; exact hwv (Sigma.mk.inj e2).1
        rw [hfin_ext _ (hcb _).symm (hrb _).symm (hmb _).symm (hnotv _) (hnotv _) (fun pv => (hbit_ne pv _).symm),
            hmid_ext _ hnotv,
            eq3 _ (hbit_ne _ _).symm (hnotv _) (hnotv _),
            eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
            eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
        exact hbits w idx
    · intro x hxc hxr hxm hxl hxb
      rw [hfin_ext x hxc hxr hxm (hxb _) (hxb _) hxl,
          hmid_ext x hxb,
          eq3 x (hxl _) (hxb _) (hxb _),
          eq2 x (hxl _) (hxl _) (hxl _),
          eq1 x hxc (hxl _) (hxl _)]
  -- Dispatch on port kind: no cascade when oldIdx = tuIdx, cascade down when flipping.
  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
  have hL : 6 ≤ bitLen Φ v := by omega
  cases kind with
  | r0 =>
    rcases hsem with ⟨hav, rfl⟩
    obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v false s hf
    have htv_eq : tvIdx.val = 4 * s + 4 := by
      dsimp only [tvIdx, portTvNat]; exact Nat.mod_eq_of_lt (by omega)
    have htu_eq : tuIdx.val = 4 * s + 3 := by
      dsimp only [tuIdx, portTuNat]; exact Nat.mod_eq_of_lt (by omega)
    have hold_tu : oldIdx = tuIdx := by
      ext; simp only [oldIdx, hav, Bool.false_eq_true, ↓reduceIte, bitMatch0, htv_eq, htu_eq]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; rfl
    refine finish_from_tu μ3 Relation.ReflTransGen.refl acc3
      (by change μ3.val (.inl (.bit ⟨v, tuIdx⟩)) = .inl (.bit ⟨v, tuIdx⟩); rw [← hold_tu]; exact m3_old)
      (fun _ _ => rfl) ?_ (fun _ _ => rfl) ?_
    · intro idx h1 h2
      have hne_old : idx ≠ oldIdx := by rwa [hold_tu]
      rw [eq3 _ (hbit_ne _ _).symm
            (fun e => h1 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
            (fun e => hne_old (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2)),
          eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
          eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
      exact hbits v idx
    · simp only [hav, Bool.false_eq_true, ↓reduceIte]
      have h1 : bitMatch0 Φ v tvIdx = tuIdx := by simpa [oldIdx, hav] using hold_tu
      exact ⟨h1, by rw [← h1, bitMatch0_involutive]⟩
  | r1 =>
    rcases hsem with ⟨hav, rfl⟩
    obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v true s hf
    have htv_eq : tvIdx.val = 4 * s + 5 := by
      dsimp only [tvIdx, portTvNat]; exact Nat.mod_eq_of_lt (by omega)
    have htu_eq : tuIdx.val = 4 * s + 4 := by
      dsimp only [tuIdx, portTuNat]; exact Nat.mod_eq_of_lt (by omega)
    have hold_tu : oldIdx = tuIdx := by
      ext; simp only [oldIdx, hav, ↓reduceIte, bitMatch1, htv_eq, htu_eq]
      rw [dif_neg (by omega)]; rfl
    refine finish_from_tu μ3 Relation.ReflTransGen.refl acc3
      (by change μ3.val (.inl (.bit ⟨v, tuIdx⟩)) = .inl (.bit ⟨v, tuIdx⟩); rw [← hold_tu]; exact m3_old)
      (fun _ _ => rfl) ?_ (fun _ _ => rfl) ?_
    · intro idx h1 h2
      have hne_old : idx ≠ oldIdx := by rwa [hold_tu]
      rw [eq3 _ (hbit_ne _ _).symm
            (fun e => h1 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
            (fun e => hne_old (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2)),
          eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
          eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
      exact hbits v idx
    · simp only [hav, ↓reduceIte]
      have h1 : bitMatch1 Φ v tvIdx = tuIdx := by simpa [oldIdx, hav] using hold_tu
      have h2 : bitMatch1 Φ v tuIdx = tvIdx := by
        ext; simp only [bitMatch1, htv_eq, htu_eq]; rw [dif_pos (by omega)]
      exact ⟨h1, h2⟩
  | f01 =>
    dsimp only [ModSucceeds] at hsem; subst hsem
    have htv_eq : tvIdx.val = 0 := by
      dsimp only [tvIdx, portTvNat]; exact Nat.mod_eq_of_lt (by omega)
    have htu_eq : tuIdx.val = 1 := by
      dsimp only [tuIdx, portTuNat]; exact Nat.mod_eq_of_lt (by omega)
    have hpair_f01 : (if Function.update a v true v then bitMatch1 Φ v tvIdx else bitMatch0 Φ v tvIdx) = tuIdx ∧
        (if Function.update a v true v then bitMatch1 Φ v tuIdx else bitMatch0 Φ v tuIdx) = tvIdx := by
      simp only [Function.update_self, ↓reduceIte]
      constructor <;> (ext; simp [bitMatch1, htv_eq, htu_eq, Nat.mod_eq_of_lt (by omega : 1 < bitLen Φ v)])
    cases hav : a v with
    | true =>
      have hold_tu : oldIdx = tuIdx := by
        ext; simp [oldIdx, hav, bitMatch1, htv_eq, htu_eq, Nat.mod_eq_of_lt (by omega : 1 < bitLen Φ v)]
      refine finish_from_tu μ3 Relation.ReflTransGen.refl acc3
        (by change μ3.val (.inl (.bit ⟨v, tuIdx⟩)) = .inl (.bit ⟨v, tuIdx⟩); rw [← hold_tu]; exact m3_old)
        (fun _ _ => rfl) ?_ (fun w hw => Function.update_of_ne hw _ _) hpair_f01
      intro idx h1 h2
      have hne_old : idx ≠ oldIdx := by rwa [hold_tu]
      rw [eq3 _ (hbit_ne _ _).symm
            (fun e => h1 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
            (fun e => hne_old (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2)),
          eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
          eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
      simpa [hav, Function.update_self] using hbits v idx
    | false =>
      set t := 2 * numReads Φ v + 2
      have htop : 1 + 2 * t = bitLen Φ v - 1 := by omega
      have hold_top : oldIdx = ⟨1 + 2 * t, by omega⟩ := by
        ext; simp [oldIdx, hav, bitMatch0, htv_eq, htop]
      have hsing3 : μ3.val (bitV Φ k v (1 + 2 * t) (by omega)) = bitV Φ k v (1 + 2 * t) (by omega) := by
        simpa [hold_top] using m3_old
      have hpair3 : ∀ j (hj : j < t),
          μ3.val (bitV Φ k v (1 + 2 * j + 1) (by omega)) = bitV Φ k v (1 + 2 * j) (by omega) ∧
          μ3.val (bitV Φ k v (1 + 2 * j) (by omega)) = bitV Φ k v (1 + 2 * j + 1) (by omega) := by
        intro j hj
        have hread : ∀ m (hm : 1 ≤ m) (hmlt : m < bitLen Φ v - 1),
            μ3.val (bitV Φ k v m (by omega)) = .inl (.bit ⟨v, bitMatch0 Φ v ⟨m, by omega⟩⟩) := by
          intro m hm hmlt
          rw [eq3 _ (hbit_ne _ _).symm
                (by change bitV Φ k v m (by omega) ≠ bitV Φ k v tvIdx.val tvIdx.isLt; exact bitV_ne (by omega))
                (by change bitV Φ k v m (by omega) ≠ bitV Φ k v oldIdx.val oldIdx.isLt
                    have hv := congrArg Fin.val hold_top; dsimp only at hv; exact bitV_ne (by omega)),
              eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
              eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
          simpa [hav] using hbits v ⟨m, by omega⟩
        constructor
        · rw [hread (1 + 2 * j + 1) (by omega) (by omega)]
          apply congrArg (fun idx : Fin (bitLen Φ v) => (Sum.inl (.bit ⟨v, idx⟩) : QBFV Φ k))
          ext; simp only [bitMatch0]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; dsimp
        · rw [hread (1 + 2 * j) (by omega) (by omega)]
          apply congrArg (fun idx : Fin (bitLen Φ v) => (Sum.inl (.bit ⟨v, idx⟩) : QBFV Φ k))
          ext; simp only [bitMatch0]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      obtain ⟨μ4, hrc4, acc4, h4_tu, h4_pair, h4_ext⟩ :=
        bit_cascade_down hk v 1 t (by omega) acc3 hsing3 hpair3
      refine finish_from_tu μ4 hrc4 acc4 ?_ ?_ ?_ (fun w hw => Function.update_of_ne hw _ _) hpair_f01
      · have : tu = bitV Φ k v 1 (by omega) := by
          change bitV Φ k v tuIdx.val tuIdx.isLt = _; exact bitV_congr htu_eq
        rw [this]; exact h4_tu
      · intro x hxb; exact h4_ext x (fun m hm => hxb ⟨1 + m, by omega⟩)
      · intro idx h1 h2
        have hidx2 : 2 ≤ idx.val := by
          have : idx.val ≠ 0 := fun h => h1 (Fin.ext (by omega))
          have : idx.val ≠ 1 := fun h => h2 (Fin.ext (by omega))
          omega
        simp only [Function.update_self, ↓reduceIte]
        by_cases hev : idx.val % 2 = 0
        · have hj : (idx.val - 2) / 2 < t := by omega
          have hp := (h4_pair ((idx.val - 2) / 2) hj).1
          have hbm : bitMatch1 Φ v idx = ⟨idx.val + 1, by omega⟩ := by
            ext; simp only [bitMatch1, hev, ↓reduceDIte]
          rw [hbm]
          change μ4.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val + 1) (by omega)
          rw [bitV_congr (show idx.val = 1 + 2 * ((idx.val - 2) / 2) + 1 by omega),
              bitV_congr (show idx.val + 1 = 1 + 2 * ((idx.val - 2) / 2) + 2 by omega)]
          exact hp
        · have hj : (idx.val - 3) / 2 < t := by omega
          have hp := (h4_pair ((idx.val - 3) / 2) hj).2
          have hbm : bitMatch1 Φ v idx = ⟨idx.val - 1, by omega⟩ := by
            ext; simp only [bitMatch1, hev, ↓reduceDIte]
          rw [hbm]
          change μ4.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val - 1) (by omega)
          rw [bitV_congr (show idx.val = 1 + 2 * ((idx.val - 3) / 2) + 2 by omega),
              bitV_congr (show idx.val - 1 = 1 + 2 * ((idx.val - 3) / 2) + 1 by omega)]
          exact hp
  | f10 =>
    dsimp only [ModSucceeds] at hsem; subst hsem
    have htv_eq : tvIdx.val = bitLen Φ v - 1 := by
      change (4 * numReads Φ v + 5) % bitLen Φ v = bitLen Φ v - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have htu_eq : tuIdx.val = 0 := by
      dsimp only [tuIdx, portTuNat]; exact Nat.mod_eq_of_lt (by omega)
    have hpair_f10 : (if Function.update a v false v then bitMatch1 Φ v tvIdx else bitMatch0 Φ v tvIdx) = tuIdx ∧
        (if Function.update a v false v then bitMatch1 Φ v tuIdx else bitMatch0 Φ v tuIdx) = tvIdx := by
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
      constructor
      · ext; simp [bitMatch0, htv_eq, htu_eq, show bitLen Φ v - 1 ≠ 0 by omega]
      · ext; simp [bitMatch0, htv_eq, htu_eq]
    cases hav : a v with
    | false =>
      have hold_tu : oldIdx = tuIdx := by
        ext; simp [oldIdx, hav, bitMatch0, htv_eq, htu_eq, show bitLen Φ v - 1 ≠ 0 by omega]
      refine finish_from_tu μ3 Relation.ReflTransGen.refl acc3
        (by change μ3.val (.inl (.bit ⟨v, tuIdx⟩)) = .inl (.bit ⟨v, tuIdx⟩); rw [← hold_tu]; exact m3_old)
        (fun _ _ => rfl) ?_ (fun w hw => Function.update_of_ne hw _ _) hpair_f10
      intro idx h1 h2
      have hne_old : idx ≠ oldIdx := by rwa [hold_tu]
      rw [eq3 _ (hbit_ne _ _).symm
            (fun e => h1 (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2))
            (fun e => hne_old (by injection e with e1; injection e1 with e2; exact eq_of_heq (Sigma.mk.inj e2).2)),
          eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
          eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
      simpa [hav, Function.update_self] using hbits v idx
    | true =>
      set t := 2 * numReads Φ v + 2
      have htop : 0 + 2 * t = bitLen Φ v - 2 := by omega
      have hold_top : oldIdx = ⟨0 + 2 * t, by omega⟩ := by
        ext; simp only [oldIdx, hav, ↓reduceIte, bitMatch1, htv_eq, htop]
        rw [dif_neg (by omega)]; dsimp; omega
      have hsing3 : μ3.val (bitV Φ k v (0 + 2 * t) (by omega)) = bitV Φ k v (0 + 2 * t) (by omega) := by
        simpa [hold_top] using m3_old
      have hpair3 : ∀ j (hj : j < t),
          μ3.val (bitV Φ k v (0 + 2 * j + 1) (by omega)) = bitV Φ k v (0 + 2 * j) (by omega) ∧
          μ3.val (bitV Φ k v (0 + 2 * j) (by omega)) = bitV Φ k v (0 + 2 * j + 1) (by omega) := by
        intro j hj
        have hread : ∀ m (hmlt : m < bitLen Φ v - 2),
            μ3.val (bitV Φ k v m (by omega)) = .inl (.bit ⟨v, bitMatch1 Φ v ⟨m, by omega⟩⟩) := by
          intro m hmlt
          rw [eq3 _ (hbit_ne _ _).symm
                (by change bitV Φ k v m (by omega) ≠ bitV Φ k v tvIdx.val tvIdx.isLt; exact bitV_ne (by omega))
                (by change bitV Φ k v m (by omega) ≠ bitV Φ k v oldIdx.val oldIdx.isLt
                    have hv := congrArg Fin.val hold_top; dsimp only at hv; exact bitV_ne (by omega)),
              eq2 _ (hbit_ne _ _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm,
              eq1 _ (hcb _).symm (hbit_ne _ _).symm (hbit_ne _ _).symm]
          simpa [hav] using hbits v ⟨m, by omega⟩
        constructor
        · rw [hread (0 + 2 * j + 1) (by omega)]
          apply congrArg (fun idx : Fin (bitLen Φ v) => (Sum.inl (.bit ⟨v, idx⟩) : QBFV Φ k))
          ext; simp only [bitMatch1]; rw [dif_neg (by omega)]; dsimp
        · rw [hread (0 + 2 * j) (by omega)]
          apply congrArg (fun idx : Fin (bitLen Φ v) => (Sum.inl (.bit ⟨v, idx⟩) : QBFV Φ k))
          ext; simp only [bitMatch1]; rw [dif_pos (by omega)]
      obtain ⟨μ4, hrc4, acc4, h4_tu, h4_pair, h4_ext⟩ :=
        bit_cascade_down hk v 0 t (by omega) acc3 hsing3 hpair3
      refine finish_from_tu μ4 hrc4 acc4 ?_ ?_ ?_ (fun w hw => Function.update_of_ne hw _ _) hpair_f10
      · have : tu = bitV Φ k v 0 (by omega) := by
          change bitV Φ k v tuIdx.val tuIdx.isLt = _; exact bitV_congr htu_eq
        rw [this]; exact h4_tu
      · intro x hxb; exact h4_ext x (fun m hm => hxb ⟨0 + m, by omega⟩)
      · intro idx h1 h2
        have hidx1 : 1 ≤ idx.val := by
          have : idx.val ≠ 0 := fun h => h2 (Fin.ext (by omega)); omega
        have hidxlt : idx.val < bitLen Φ v - 1 := by
          have : idx.val ≠ bitLen Φ v - 1 := fun h => h1 (Fin.ext (by omega)); omega
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hod : idx.val % 2 = 1
        · have hj : (idx.val - 1) / 2 < t := by omega
          have hp := (h4_pair ((idx.val - 1) / 2) hj).1
          have hbm : bitMatch0 Φ v idx = ⟨idx.val + 1, by omega⟩ := by
            ext; simp only [bitMatch0]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos hod]
          rw [hbm]
          change μ4.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val + 1) (by omega)
          rw [bitV_congr (show idx.val = 0 + 2 * ((idx.val - 1) / 2) + 1 by omega),
              bitV_congr (show idx.val + 1 = 0 + 2 * ((idx.val - 1) / 2) + 2 by omega)]
          exact hp
        · have hj : (idx.val - 2) / 2 < t := by omega
          have hp := (h4_pair ((idx.val - 2) / 2) hj).2
          have hbm : bitMatch0 Φ v idx = ⟨idx.val - 1, by omega⟩ := by
            ext; simp only [bitMatch0]
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg hod]
          rw [hbm]
          change μ4.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val - 1) (by omega)
          rw [bitV_congr (show idx.val = 0 + 2 * ((idx.val - 2) / 2) + 2 by omega),
              bitV_congr (show idx.val - 1 = 0 + 2 * ((idx.val - 2) / 2) + 1 by omega)]
          exact hp

-- Sub-context constructors for structural recursion on `Prog`

theorem modCtx_seq0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.seq2 m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.seq2 m0 m1) caller ret lift) :
    ModCtx Φ k m0 (lift (.inl .p0)) (lift (.inl .p1)) (fun w => lift (.inr (.inl w))) where
  inj _ _ h := by have := hctx.inj h; injection this with h1; exact Sum.inl.inj h1
  pref z := by rw [hctx.pref (.inr (.inl z))]; rfl
  ne_caller _ h := by have := hctx.inj h; cases this
  ne_ret _ h := by have := hctx.inj h; cases this
  caller_ne_ret h := by have := hctx.inj h; cases this
  ne_bit z b := hctx.ne_bit (.inr (.inl z)) b
  port_uniq v kind s := by have := hctx.port_uniq v kind s; simp [portCount] at this; omega
  port_spec v kind s f hf :=
    hctx.port_spec v kind s (fun p => .inr (.inl (f p))) (by simp [findPort, hf])

theorem modCtx_seq1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.seq2 m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.seq2 m0 m1) caller ret lift) :
    ModCtx Φ k m1 (lift (.inl .p1)) (lift (.inl .p2)) (fun w => lift (.inr (.inr w))) where
  inj _ _ h := by have := hctx.inj h; injection this with h1; exact Sum.inr.inj h1
  pref z := by rw [hctx.pref (.inr (.inr z))]; rfl
  ne_caller _ h := by have := hctx.inj h; cases this
  ne_ret _ h := by have := hctx.inj h; cases this
  caller_ne_ret h := by have := hctx.inj h; cases this
  ne_bit z b := hctx.ne_bit (.inr (.inr z)) b
  port_uniq v kind s := by have := hctx.port_uniq v kind s; simp [portCount] at this; omega
  port_spec v kind s f hf := by
    have h1 : portCount m1 v kind s ≠ 0 := by
      intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
    have hu := hctx.port_uniq v kind s
    simp only [portCount] at hu
    have h0 : findPort m0 v kind s = none := (findPort_eq_none_iff m0 v kind s).mpr (by omega)
    exact hctx.port_spec v kind s (fun p => .inr (.inr (f p))) (by simp [findPort, h0, hf])

theorem modCtx_choice0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.choice m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.choice m0 m1) caller ret lift) :
    ModCtx Φ k m0 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inl w))) where
  inj _ _ h := by have := hctx.inj h; injection this with h1; exact Sum.inl.inj h1
  pref z := by rw [hctx.pref (.inr (.inl z))]; rfl
  ne_caller _ h := by have := hctx.inj h; cases this
  ne_ret _ h := by have := hctx.inj h; cases this
  caller_ne_ret h := by have := hctx.inj h; cases this
  ne_bit z b := hctx.ne_bit (.inr (.inl z)) b
  port_uniq v kind s := by have := hctx.port_uniq v kind s; simp [portCount] at this; omega
  port_spec v kind s f hf :=
    hctx.port_spec v kind s (fun p => .inr (.inl (f p))) (by simp [findPort, hf])

theorem modCtx_choice1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.choice m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.choice m0 m1) caller ret lift) :
    ModCtx Φ k m1 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inr w))) where
  inj _ _ h := by have := hctx.inj h; injection this with h1; exact Sum.inr.inj h1
  pref z := by rw [hctx.pref (.inr (.inr z))]; rfl
  ne_caller _ h := by have := hctx.inj h; cases this
  ne_ret _ h := by have := hctx.inj h; cases this
  caller_ne_ret h := by have := hctx.inj h; cases this
  ne_bit z b := hctx.ne_bit (.inr (.inr z)) b
  port_uniq v kind s := by have := hctx.port_uniq v kind s; simp [portCount] at this; omega
  port_spec v kind s f hf := by
    have h1 : portCount m1 v kind s ≠ 0 := by
      intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
    have hu := hctx.port_uniq v kind s
    simp only [portCount] at hu
    have h0 : findPort m0 v kind s = none := (findPort_eq_none_iff m0 v kind s).mpr (by omega)
    exact hctx.port_spec v kind s (fun p => .inr (.inr (f p))) (by simp [findPort, h0, hf])

theorem modCtx_forall_body {Φ : QBF} {k : ℕ}
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift) :
    ModCtx Φ k body (lift (.inl .di)) (lift (.inl .be)) (fun w => lift (.inr (.inl w))) where
  inj _ _ h := by have := hctx.inj h; injection this with h1; exact Sum.inl.inj h1
  pref z := by rw [hctx.pref (.inr (.inl z))]; rfl
  ne_caller _ h := by have := hctx.inj h; cases this
  ne_ret _ h := by have := hctx.inj h; cases this
  caller_ne_ret h := by have := hctx.inj h; cases this
  ne_bit z b := hctx.ne_bit (.inr (.inl z)) b
  port_uniq w kind s := by have := hctx.port_uniq w kind s; simp [portCount] at this; omega
  port_spec w kind s f hf := by
    have hb : portCount body w kind s ≠ 0 := by
      intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
    have hu := hctx.port_uniq w kind s
    simp only [portCount] at hu
    have hc0 : ¬ (v = w ∧ kind = .r0 ∧ s = s0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hu; omega
    have hc1 : ¬ (v = w ∧ kind = .r1 ∧ s = s1) := by rintro ⟨rfl, rfl, rfl⟩; simp at hu; omega
    have hc2 : ¬ (v = w ∧ kind = .f01 ∧ s = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hu; omega
    have hc3 : ¬ (v = w ∧ kind = .f10 ∧ s = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hu; omega
    exact hctx.port_spec w kind s (fun p => .inr (.inl (f p)))
      (by simp [findPort, hc0, hc1, hc2, hc3, hf])

/-- Noop module execution and unwinding (4 steps). -/
theorem noop_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {caller ret m_cal : QBFV Φ k} {lift : ModV (.noop : Prog Φ.qprefix.length) → QBFV Φ k}
    (hctx : ModCtx Φ k .noop caller ret lift)
    (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal)
    (hm_ne : ∀ u, lift u ≠ m_cal)
    (hcal_ent : lift NoopV.ent ∈ qbfPref Φ k caller ∧
      qbfRank Φ hk caller (lift NoopV.ent) + k ≤ qbfRank Φ hk caller caller)
    (hret_steal : lift NoopV.out ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift NoopV.out) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift NoopV.ent))
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hquiet : ModQuiet lift μ)
    (h_cal : μ.val caller = caller)
    (h_ret : μ.val ret = m_cal) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet lift μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ u, x ≠ lift u) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : NoopV}, u1 ≠ u2 → lift u1 ≠ lift u2 := fun h e => h (hctx.inj e)
  -- Step 1: {caller, ent} (frees out)
  have hr1 : qbfRank Φ hk (lift NoopV.ent) caller + k ≤ qbfRank Φ hk (lift NoopV.ent) (lift NoopV.out) := by
    have heq : qbfPref Φ k (lift NoopV.ent) = [] ++ caller :: padBlock Φ k 0 ++ lift NoopV.out :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_cal, m1_ent, m1_out, eq1⟩ :=
    step_transfer hk hacc h_cal (hquiet NoopV.ent) (hne (by simp [modRest])) hcal_ent.1 hcal_ent.2 hr1
  -- Step 2: {out, ret} (frees m_cal)
  have h1_ret : μ1.val ret = m_cal := by
    rw [eq1 _ hctx.caller_ne_ret.symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm]; exact h_ret
  have hr2 : ret ∈ qbfPref Φ k (lift NoopV.out) ∧
      qbfRank Φ hk (lift NoopV.out) ret + k ≤ qbfRank Φ hk (lift NoopV.out) (lift NoopV.out) := by
    have heq : qbfPref Φ k (lift NoopV.out) = ([lift NoopV.ent] ++ padBlock Φ k 0) ++ ret :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  obtain ⟨μ2, st2, acc2, m2_out, m2_ret, m2_m, eq2⟩ :=
    step_transfer hk acc1 m1_out h1_ret hrm.symm hr2.1 hr2.2 hret_steal.2
  -- Step 3: {m_cal, caller} (frees ent)
  have h2_cal : μ2.val caller = lift NoopV.ent := by
    rw [eq2 _ (hctx.ne_caller _).symm hctx.caller_ne_ret hcm]; exact m1_cal
  obtain ⟨μ3, st3, acc3, m3_m, m3_cal, m3_ent, eq3⟩ :=
    step_transfer hk acc2 m2_m h2_cal (hctx.ne_caller _) hhand.1 hhand.2.1 hhand.2.2
  -- Step 4: {ent, out} (frees ret)
  have h3_out : μ3.val (lift NoopV.out) = ret := by
    rw [eq3 _ (hm_ne _) (hctx.ne_caller _) (hne (by decide))]; exact m2_out
  have hr4u : lift NoopV.out ∈ qbfPref Φ k (lift NoopV.ent) ∧
      qbfRank Φ hk (lift NoopV.ent) (lift NoopV.out) + k ≤ qbfRank Φ hk (lift NoopV.ent) (lift NoopV.ent) := by
    have heq : qbfPref Φ k (lift NoopV.ent) = ([caller] ++ padBlock Φ k 0) ++ lift NoopV.out :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr4v : qbfRank Φ hk (lift NoopV.out) (lift NoopV.ent) + k ≤ qbfRank Φ hk (lift NoopV.out) ret := by
    have heq : qbfPref Φ k (lift NoopV.out) = [] ++ lift NoopV.ent :: padBlock Φ k 0 ++ ret :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ4, st4, acc4, m4_ent, m4_out, m4_ret, eq4⟩ :=
    step_transfer hk acc3 m3_ent h3_out (hctx.ne_ret _).symm hr4u.1 hr4u.2 hr4v
  refine ⟨μ4,
    Relation.ReflTransGen.head st1 (Relation.ReflTransGen.head st2
      (Relation.ReflTransGen.head st3 (Relation.ReflTransGen.head st4 Relation.ReflTransGen.refl))),
    acc4, ?_, ?_, ?_, m4_ret, ?_⟩
  · intro u; cases u
    · exact m4_ent
    · exact m4_out
  · rw [eq4 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm hctx.caller_ne_ret]; exact m3_cal
  · rw [eq4 _ (hm_ne _).symm (hm_ne _).symm hrm.symm]; exact m3_m
  · intro x hxc hxr hxm hxl
    rw [eq4 x (hxl _) (hxl _) hxr, eq3 x hxm hxc (hxl _), eq2 x (hxl _) hxr hxm,
        eq1 x hxc (hxl _) (hxl _)]


/-- Execution and unwinding of `seq2 m0 m1` given execution witnesses for `m0` and `m1`. -/
theorem seq2_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length}
    {caller ret m_cal : QBFV Φ k} {lift : ModV (.seq2 m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.seq2 m0 m1) caller ret lift)
    (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal)
    (hm_ne : ∀ u, lift u ≠ m_cal)
    (hcb : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hrb : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hmb : ∀ b : BitV Φ, m_cal ≠ .inl (.bit b))
    (hcal_ent : lift (.inl .ent) ∈ qbfPref Φ k caller ∧
      qbfRank Φ hk caller (lift (.inl .ent)) + k ≤ qbfRank Φ hk caller caller)
    (hret_steal : lift (.inl .p2) ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift (.inl .p2)) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift (.inl .ent)))
    {a a1 a' : Fin Φ.qprefix.length → Bool}
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hquiet : ModQuiet lift μ)
    (hbits : BitsAt Φ k a μ)
    (h_cal : μ.val caller = caller)
    (h_ret : μ.val ret = m_cal)
    (run0 : ∀ {μ0 : Matching (QBFV Φ k)}, IsAcceptable (qbfGraph Φ hk) μ0 →
      ModQuiet (fun w => lift (.inr (.inl w))) μ0 → BitsAt Φ k a μ0 →
      μ0.val (lift (.inl .p0)) = lift (.inl .p0) →
      μ0.val (lift (.inl .p1)) = lift (.inl .m0) →
      ∃ μ', KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ0 μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        ModQuiet (fun w => lift (.inr (.inl w))) μ' ∧ BitsAt Φ k a1 μ' ∧
        μ'.val (lift (.inl .p0)) = lift (.inl .m0) ∧
        μ'.val (lift (.inl .m0)) = lift (.inl .p0) ∧
        μ'.val (lift (.inl .p1)) = lift (.inl .p1) ∧
        ∀ x, x ≠ lift (.inl .p0) → x ≠ lift (.inl .p1) → x ≠ lift (.inl .m0) →
          (∀ w, x ≠ lift (.inr (.inl w))) → (∀ b : BitV Φ, x ≠ .inl (.bit b)) →
          μ'.val x = μ0.val x)
    (run1 : ∀ {μ1 : Matching (QBFV Φ k)}, IsAcceptable (qbfGraph Φ hk) μ1 →
      ModQuiet (fun w => lift (.inr (.inr w))) μ1 → BitsAt Φ k a1 μ1 →
      μ1.val (lift (.inl .p1)) = lift (.inl .p1) →
      μ1.val (lift (.inl .p2)) = lift (.inl .m1) →
      ∃ μ', KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ1 μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        ModQuiet (fun w => lift (.inr (.inr w))) μ' ∧ BitsAt Φ k a' μ' ∧
        μ'.val (lift (.inl .p1)) = lift (.inl .m1) ∧
        μ'.val (lift (.inl .m1)) = lift (.inl .p1) ∧
        μ'.val (lift (.inl .p2)) = lift (.inl .p2) ∧
        ∀ x, x ≠ lift (.inl .p1) → x ≠ lift (.inl .p2) → x ≠ lift (.inl .m1) →
          (∀ w, x ≠ lift (.inr (.inr w))) → (∀ b : BitV Φ, x ≠ .inl (.bit b)) →
          μ'.val x = μ1.val x) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet lift μ' ∧
      BitsAt Φ k a' μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ u, x ≠ lift u) →
           (∀ b : BitV Φ, x ≠ .inl (.bit b)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : SeqV ⊕ ModV m0 ⊕ ModV m1}, u1 ≠ u2 → lift u1 ≠ lift u2 := fun h e => h (hctx.inj e)
  -- Step 1: {caller, ent} (frees p0)
  have hr1 : qbfRank Φ hk (lift (.inl .ent)) caller + k ≤ qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .p0)) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        [] ++ caller :: padBlock Φ k 0 ++ lift (.inl .p0) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_cal, m1_ent, m1_p0, eq1⟩ :=
    step_transfer hk hacc h_cal (hquiet (.inl .ent)) (hne (by simp [modRest])) hcal_ent.1 hcal_ent.2 hr1
  -- Run m0
  have h1_q0 : ModQuiet (fun w => lift (.inr (.inl w))) μ1 := fun w => by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]; exact hquiet (.inr (.inl w))
  have h1_bits : BitsAt Φ k a μ1 := fun v idx => by
    rw [eq1 _ (hcb _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm]; exact hbits v idx
  have h1_p1 : μ1.val (lift (.inl .p1)) = lift (.inl .m0) := by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]; exact hquiet (.inl .p1)
  obtain ⟨μ2, hr2, acc2, h2_q0, h2_bits, m2_p0, m2_m0, m2_p1, eq2⟩ :=
    run0 acc1 h1_q0 h1_bits m1_p0 h1_p1
  -- Run m1
  have h2_q1 : ModQuiet (fun w => lift (.inr (.inr w))) μ2 := fun w => by
    rw [eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
        eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]
    exact hquiet (.inr (.inr w))
  have h2_p2 : μ2.val (lift (.inl .p2)) = lift (.inl .m1) := by
    rw [eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
        eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]
    exact hquiet (.inl .p2)
  obtain ⟨μ3, hr3, acc3, h3_q1, h3_bits, m3_p1, m3_m1, m3_p2, eq3⟩ :=
    run1 acc2 h2_q1 h2_bits m2_p1 h2_p2
  -- Step 4: {p2, ret} (frees m_cal)
  have h3_ret : μ3.val ret = m_cal := by
    rw [eq3 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (fun _ => (hctx.ne_ret _).symm) hrb,
        eq2 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (fun _ => (hctx.ne_ret _).symm) hrb,
        eq1 _ hctx.caller_ne_ret.symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm]
    exact h_ret
  have hr4 : ret ∈ qbfPref Φ k (lift (.inl .p2)) ∧
      qbfRank Φ hk (lift (.inl .p2)) ret + k ≤ qbfRank Φ hk (lift (.inl .p2)) (lift (.inl .p2)) := by
    have heq : qbfPref Φ k (lift (.inl .p2)) =
        ([lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0 ++ [lift (.inl .m1)] ++ padBlock Φ k 1) ++
          ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  obtain ⟨μ4, st4, acc4, m4_p2, m4_ret, m4_m, eq4⟩ :=
    step_transfer hk acc3 m3_p2 h3_ret hrm.symm hr4.1 hr4.2 hret_steal.2
  -- Step 5: {m_cal, caller} (frees ent)
  have h4_cal : μ4.val caller = lift (.inl .ent) := by
    rw [eq4 _ (hctx.ne_caller _).symm hctx.caller_ne_ret hcm,
        eq3 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm (fun _ => (hctx.ne_caller _).symm) hcb,
        eq2 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm (fun _ => (hctx.ne_caller _).symm) hcb]
    exact m1_cal
  obtain ⟨μ5, st5, acc5, m5_m, m5_cal, m5_ent, eq5⟩ :=
    step_transfer hk acc4 m4_m h4_cal (hctx.ne_caller _) hhand.1 hhand.2.1 hhand.2.2
  -- Step 6: {ent, p0} (frees m0)
  have h5_p0 : μ5.val (lift (.inl .p0)) = lift (.inl .m0) := by
    rw [eq5 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq4 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _),
        eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
    exact m2_p0
  have hr6u : lift (.inl .p0) ∈ qbfPref Φ k (lift (.inl .ent)) ∧
      qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .p0)) + k ≤
        qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .ent)) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        ([caller] ++ padBlock Φ k 0) ++ lift (.inl .p0) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr6v : qbfRank Φ hk (lift (.inl .p0)) (lift (.inl .ent)) + k ≤
      qbfRank Φ hk (lift (.inl .p0)) (lift (.inl .m0)) := by
    have heq : qbfPref Φ k (lift (.inl .p0)) =
        [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++
          lift (.inl .m0) :: (padBlock Φ k 1 ++ lift (.inr (.inl (ModV.ent m0))) :: padBlock Φ k 2) := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ6, st6, acc6, m6_ent, m6_p0, m6_m0, eq6⟩ :=
    step_transfer hk acc5 m5_ent h5_p0 (hne (by simp)) hr6u.1 hr6u.2 hr6v
  -- Step 7: {m0, p1} (frees m1)
  have h6_p1 : μ6.val (lift (.inl .p1)) = lift (.inl .m1) := by
    rw [eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq4 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]
    exact m3_p1
  have hr7u : lift (.inl .p1) ∈ qbfPref Φ k (lift (.inl .m0)) ∧
      qbfRank Φ hk (lift (.inl .m0)) (lift (.inl .p1)) + k ≤
        qbfRank Φ hk (lift (.inl .m0)) (lift (.inl .m0)) := by
    have heq : qbfPref Φ k (lift (.inl .m0)) =
        [] ++ lift (.inl .p1) :: (lift (.inl .p0) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp [modPref]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr7v : qbfRank Φ hk (lift (.inl .p1)) (lift (.inl .m0)) + k ≤
      qbfRank Φ hk (lift (.inl .p1)) (lift (.inl .m1)) := by
    have heq : qbfPref Φ k (lift (.inl .p1)) =
        ([lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0) ++
          lift (.inl .m0) :: padBlock Φ k 1 ++
          lift (.inl .m1) :: (padBlock Φ k 2 ++ lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 3) := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ7, st7, acc7, m7_m0, m7_p1, m7_m1, eq7⟩ :=
    step_transfer hk acc6 m6_m0 h6_p1 (hne (by simp)) hr7u.1 hr7u.2 hr7v
  -- Step 8: {m1, p2} (frees ret)
  have h7_p2 : μ7.val (lift (.inl .p2)) = ret := by
    rw [eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp))]
    exact m4_p2
  have hr8u : lift (.inl .p2) ∈ qbfPref Φ k (lift (.inl .m1)) ∧
      qbfRank Φ hk (lift (.inl .m1)) (lift (.inl .p2)) + k ≤
        qbfRank Φ hk (lift (.inl .m1)) (lift (.inl .m1)) := by
    have heq : qbfPref Φ k (lift (.inl .m1)) =
        [] ++ lift (.inl .p2) :: (lift (.inl .p1) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp [modPref]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr8v : qbfRank Φ hk (lift (.inl .p2)) (lift (.inl .m1)) + k ≤
      qbfRank Φ hk (lift (.inl .p2)) ret := by
    have heq : qbfPref Φ k (lift (.inl .p2)) =
        ([lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++
          lift (.inl .m1) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ8, st8, acc8, m8_m1, m8_p2, m8_ret, eq8⟩ :=
    step_transfer hk acc7 m7_m1 h7_p2 (hctx.ne_ret _).symm hr8u.1 hr8u.2 hr8v
  refine ⟨μ8,
    Relation.ReflTransGen.head st1
      (Relation.ReflTransGen.trans hr2
        (Relation.ReflTransGen.trans hr3
          (Relation.ReflTransGen.head st4
            (Relation.ReflTransGen.head st5
              (Relation.ReflTransGen.head st6
                (Relation.ReflTransGen.head st7
                  (Relation.ReflTransGen.head st8 Relation.ReflTransGen.refl))))))),
    acc8, ?_, ?_, ?_, ?_, m8_ret, ?_⟩
  · rintro (s | (z | z))
    · cases s
      · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
            eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m6_ent
      · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
            eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m6_p0
      · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m7_m0
      · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m7_p1
      · exact m8_m1
      · exact m8_p2
    · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
          eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq5 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
          eq4 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _),
          eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
      exact h2_q0 z
    · rw [eq8 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
          eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq5 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
          eq4 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]
      exact h3_q1 z
  · intro v idx
    rw [eq8 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hrb _).symm,
        eq7 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq6 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq5 _ (hmb _).symm (hcb _).symm (hctx.ne_bit _ _).symm,
        eq4 _ (hctx.ne_bit _ _).symm (hrb _).symm (hmb _).symm]
    exact h3_bits v idx
  · rw [eq8 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm hctx.caller_ne_ret,
        eq7 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm,
        eq6 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm]; exact m5_cal
  · rw [eq8 _ (hm_ne _).symm (hm_ne _).symm hrm.symm,
        eq7 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq6 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm]; exact m5_m
  · intro x hxc hxr hxm hxl hxb
    rw [eq8 x (hxl _) (hxl _) hxr,
        eq7 x (hxl _) (hxl _) (hxl _),
        eq6 x (hxl _) (hxl _) (hxl _),
        eq5 x hxm hxc (hxl _),
        eq4 x (hxl _) hxr hxm,
        eq3 x (hxl _) (hxl _) (hxl _) (fun _ => hxl _) hxb,
        eq2 x (hxl _) (hxl _) (hxl _) (fun _ => hxl _) hxb,
        eq1 x hxc (hxl _) (hxl _)]

/-- Execution and unwinding of `choice m0 m1` given an execution witness for the chosen branch. -/
theorem choice_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length}
    {caller ret m_cal : QBFV Φ k} {lift : ModV (.choice m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.choice m0 m1) caller ret lift)
    (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal)
    (hm_ne : ∀ u, lift u ≠ m_cal)
    (hcb : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hrb : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hmb : ∀ b : BitV Φ, m_cal ≠ .inl (.bit b))
    (hcal_ent : lift (.inl .ent) ∈ qbfPref Φ k caller ∧
      qbfRank Φ hk caller (lift (.inl .ent)) + k ≤ qbfRank Φ hk caller caller)
    (hret_steal : lift (.inl .out) ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift (.inl .out)) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift (.inl .ent)))
    {a a' : Fin Φ.qprefix.length → Bool}
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hquiet : ModQuiet lift μ)
    (hbits : BitsAt Φ k a μ)
    (h_cal : μ.val caller = caller)
    (h_ret : μ.val ret = m_cal)
    (runBranch : ∀ {μ1 : Matching (QBFV Φ k)}, IsAcceptable (qbfGraph Φ hk) μ1 →
      ModQuiet (fun w => lift (.inr (.inl w))) μ1 →
      ModQuiet (fun w => lift (.inr (.inr w))) μ1 →
      BitsAt Φ k a μ1 →
      μ1.val (lift (.inl .inp)) = lift (.inl .inp) →
      μ1.val (lift (.inl .out)) = lift (.inl .m) →
      ∃ μ', KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ1 μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        ModQuiet (fun w => lift (.inr (.inl w))) μ' ∧
        ModQuiet (fun w => lift (.inr (.inr w))) μ' ∧
        BitsAt Φ k a' μ' ∧
        μ'.val (lift (.inl .inp)) = lift (.inl .m) ∧
        μ'.val (lift (.inl .m)) = lift (.inl .inp) ∧
        μ'.val (lift (.inl .out)) = lift (.inl .out) ∧
        ∀ x, x ≠ lift (.inl .inp) → x ≠ lift (.inl .out) → x ≠ lift (.inl .m) →
          (∀ w, x ≠ lift (.inr (.inl w))) → (∀ w, x ≠ lift (.inr (.inr w))) →
          (∀ b : BitV Φ, x ≠ .inl (.bit b)) → μ'.val x = μ1.val x) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet lift μ' ∧
      BitsAt Φ k a' μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ u, x ≠ lift u) →
           (∀ b : BitV Φ, x ≠ .inl (.bit b)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : ChoiceV ⊕ ModV m0 ⊕ ModV m1}, u1 ≠ u2 → lift u1 ≠ lift u2 := fun h e => h (hctx.inj e)
  -- Step 1: {caller, ent} (frees inp)
  have hr1 : qbfRank Φ hk (lift (.inl .ent)) caller + k ≤ qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .inp)) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        [] ++ caller :: padBlock Φ k 0 ++ lift (.inl .inp) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_cal, m1_ent, m1_inp, eq1⟩ :=
    step_transfer hk hacc h_cal (hquiet (.inl .ent)) (hne (by simp [modRest])) hcal_ent.1 hcal_ent.2 hr1
  -- Run chosen branch
  have h1_q0 : ModQuiet (fun w => lift (.inr (.inl w))) μ1 := fun w => by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]; exact hquiet (.inr (.inl w))
  have h1_q1 : ModQuiet (fun w => lift (.inr (.inr w))) μ1 := fun w => by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]; exact hquiet (.inr (.inr w))
  have h1_bits : BitsAt Φ k a μ1 := fun v idx => by
    rw [eq1 _ (hcb _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm]; exact hbits v idx
  have h1_out : μ1.val (lift (.inl .out)) = lift (.inl .m) := by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp [modRest]))]; exact hquiet (.inl .out)
  obtain ⟨μ2, hr2, acc2, h2_q0, h2_q1, h2_bits, m2_inp, m2_m, m2_out, eq2⟩ :=
    runBranch acc1 h1_q0 h1_q1 h1_bits m1_inp h1_out
  -- Step 3: {out, ret} (frees m_cal)
  have h2_ret : μ2.val ret = m_cal := by
    rw [eq2 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm
            (fun _ => (hctx.ne_ret _).symm) (fun _ => (hctx.ne_ret _).symm) hrb,
        eq1 _ hctx.caller_ne_ret.symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm]
    exact h_ret
  have hr3 : ret ∈ qbfPref Φ k (lift (.inl .out)) ∧
      qbfRank Φ hk (lift (.inl .out)) ret + k ≤ qbfRank Φ hk (lift (.inl .out)) (lift (.inl .out)) := by
    have heq : qbfPref Φ k (lift (.inl .out)) =
        ([lift (.inr (.inl (ModV.out m0))), lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0 ++
          [lift (.inl .m)] ++ padBlock Φ k 1) ++ ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  obtain ⟨μ3, st3, acc3, m3_out, m3_ret, m3_m, eq3⟩ :=
    step_transfer hk acc2 m2_out h2_ret hrm.symm hr3.1 hr3.2 hret_steal.2
  -- Step 4: {m_cal, caller} (frees ent)
  have h3_cal : μ3.val caller = lift (.inl .ent) := by
    rw [eq3 _ (hctx.ne_caller _).symm hctx.caller_ne_ret hcm,
        eq2 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm
            (fun _ => (hctx.ne_caller _).symm) (fun _ => (hctx.ne_caller _).symm) hcb]
    exact m1_cal
  obtain ⟨μ4, st4, acc4, m4_m, m4_cal, m4_ent, eq4⟩ :=
    step_transfer hk acc3 m3_m h3_cal (hctx.ne_caller _) hhand.1 hhand.2.1 hhand.2.2
  -- Step 5: {ent, inp} (frees m)
  have h4_inp : μ4.val (lift (.inl .inp)) = lift (.inl .m) := by
    rw [eq4 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq3 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]
    exact m2_inp
  have hr5u : lift (.inl .inp) ∈ qbfPref Φ k (lift (.inl .ent)) ∧
      qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .inp)) + k ≤
        qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .ent)) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        ([caller] ++ padBlock Φ k 0) ++ lift (.inl .inp) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr5v : qbfRank Φ hk (lift (.inl .inp)) (lift (.inl .ent)) + k ≤
      qbfRank Φ hk (lift (.inl .inp)) (lift (.inl .m)) := by
    have heq : qbfPref Φ k (lift (.inl .inp)) =
        [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++
          lift (.inl .m) :: (padBlock Φ k 1 ++
            [lift (.inr (.inl (ModV.ent m0))), lift (.inr (.inr (ModV.ent m1)))] ++ padBlock Φ k 2) := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ5, st5, acc5, m5_ent, m5_inp, m5_m, eq5⟩ :=
    step_transfer hk acc4 m4_ent h4_inp (hne (by simp)) hr5u.1 hr5u.2 hr5v
  -- Step 6: {m, out} (frees ret)
  have h5_out : μ5.val (lift (.inl .out)) = ret := by
    rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp))]
    exact m3_out
  have hr6u : lift (.inl .out) ∈ qbfPref Φ k (lift (.inl .m)) ∧
      qbfRank Φ hk (lift (.inl .m)) (lift (.inl .out)) + k ≤
        qbfRank Φ hk (lift (.inl .m)) (lift (.inl .m)) := by
    have heq : qbfPref Φ k (lift (.inl .m)) =
        [] ++ lift (.inl .out) :: (lift (.inl .inp) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp [modPref]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr6v : qbfRank Φ hk (lift (.inl .out)) (lift (.inl .m)) + k ≤
      qbfRank Φ hk (lift (.inl .out)) ret := by
    have heq : qbfPref Φ k (lift (.inl .out)) =
        ([lift (.inr (.inl (ModV.out m0))), lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++
          lift (.inl .m) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ6, st6, acc6, m6_m, m6_out, m6_ret, eq6⟩ :=
    step_transfer hk acc5 m5_m h5_out (hctx.ne_ret _).symm hr6u.1 hr6u.2 hr6v
  refine ⟨μ6,
    Relation.ReflTransGen.head st1
      (Relation.ReflTransGen.trans hr2
        (Relation.ReflTransGen.head st3
          (Relation.ReflTransGen.head st4
            (Relation.ReflTransGen.head st5
              (Relation.ReflTransGen.head st6 Relation.ReflTransGen.refl))))),
    acc6, ?_, ?_, ?_, ?_, m6_ret, ?_⟩
  · rintro (c | (z | z))
    · cases c
      · rw [eq6 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m5_ent
      · rw [eq6 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m5_inp
      · exact m6_m
      · exact m6_out
    · rw [eq6 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
          eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq4 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
          eq3 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]
      exact h2_q0 z
    · rw [eq6 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
          eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq4 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
          eq3 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]
      exact h2_q1 z
  · intro v idx
    rw [eq6 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hrb _).symm,
        eq5 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq4 _ (hmb _).symm (hcb _).symm (hctx.ne_bit _ _).symm,
        eq3 _ (hctx.ne_bit _ _).symm (hrb _).symm (hmb _).symm]
    exact h2_bits v idx
  · rw [eq6 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm hctx.caller_ne_ret,
        eq5 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm]; exact m4_cal
  · rw [eq6 _ (hm_ne _).symm (hm_ne _).symm hrm.symm,
        eq5 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm]; exact m4_m
  · intro x hxc hxr hxm hxl hxb
    rw [eq6 x (hxl _) (hxl _) hxr,
        eq5 x (hxl _) (hxl _) (hxl _),
        eq4 x hxm hxc (hxl _),
        eq3 x (hxl _) hxr hxm,
        eq2 x (hxl _) (hxl _) (hxl _) (fun _ => hxl _) (fun _ => hxl _) hxb,
        eq1 x hxc (hxl _) (hxl _)]


/-- Single pass through the `forallVar` body+read dispatcher (branch `b = false` from `p0` to `p1`,
or branch `b = true` from `p2` to `p3`). Restores the dispatcher, `body`, and read port `P idx`
to rest while pairing `(p_in, m_out)` and leaving `p_out` single. -/
theorem forall_dispatch_run {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (b : Bool)
    {a : Fin Φ.qprefix.length → Bool} (ha_v : a v = b)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hbody_q : ModQuiet (fun w => lift (.inr (.inl w))) μ)
    (hport_q : ∀ pv, μ.val (lift (.inr (.inr (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩, pv)))) =
      lift (.inr (.inr (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩, portRest pv))))
    (hbits : BitsAt Φ k a μ)
    (h_de : μ.val (lift (.inl .de)) = lift (.inl .di))
    (h_mbt : μ.val (lift (.inl .mbt)) = lift (.inl .be))
    (h_mb : μ.val (lift (.inl (if b then .mb1 else .mb0))) = lift (.inl (if b then .o1 else .o0)))
    (h_pin : μ.val (lift (.inl (if b then .p 2 else .p 0))) = lift (.inl (if b then .p 2 else .p 0)))
    (h_pout : μ.val (lift (.inl (if b then .p 3 else .p 1))) = lift (.inl (if b then .m 2 else .m 0)))
    (runBody : ∀ {μ1 : Matching (QBFV Φ k)}, IsAcceptable (qbfGraph Φ hk) μ1 →
      ModQuiet (fun w => lift (.inr (.inl w))) μ1 → BitsAt Φ k a μ1 →
      μ1.val (lift (.inl .di)) = lift (.inl .di) →
      μ1.val (lift (.inl .be)) = lift (.inl .mbt) →
      ∃ μ', KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ1 μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        ModQuiet (fun w => lift (.inr (.inl w))) μ' ∧ BitsAt Φ k a μ' ∧
        μ'.val (lift (.inl .di)) = lift (.inl .mbt) ∧
        μ'.val (lift (.inl .mbt)) = lift (.inl .di) ∧
        μ'.val (lift (.inl .be)) = lift (.inl .be) ∧
        ∀ x, x ≠ lift (.inl .di) → x ≠ lift (.inl .be) → x ≠ lift (.inl .mbt) →
          (∀ w, x ≠ lift (.inr (.inl w))) → (∀ bt : BitV Φ, x ≠ .inl (.bit bt)) →
          μ'.val x = μ1.val x) :
    let p_in : ForallV := if b then .p 2 else .p 0
    let p_out : ForallV := if b then .p 3 else .p 1
    let m_out : ForallV := if b then .m 2 else .m 0
    let mb : ForallV := if b then .mb1 else .mb0
    let ob : ForallV := if b then .o1 else .o0
    let pidx : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet (fun w => lift (.inr (.inl w))) μ' ∧
      (∀ pv, μ'.val (lift (.inr (.inr (pidx, pv)))) = lift (.inr (.inr (pidx, portRest pv)))) ∧
      BitsAt Φ k a μ' ∧
      μ'.val (lift (.inl .de)) = lift (.inl .di) ∧
      μ'.val (lift (.inl .di)) = lift (.inl .de) ∧
      μ'.val (lift (.inl .mbt)) = lift (.inl .be) ∧
      μ'.val (lift (.inl .be)) = lift (.inl .mbt) ∧
      μ'.val (lift (.inl mb)) = lift (.inl ob) ∧
      μ'.val (lift (.inl ob)) = lift (.inl mb) ∧
      μ'.val (lift (.inl p_in)) = lift (.inl m_out) ∧
      μ'.val (lift (.inl m_out)) = lift (.inl p_in) ∧
      μ'.val (lift (.inl p_out)) = lift (.inl p_out) ∧
      ∀ x, x ≠ lift (.inl p_in) → x ≠ lift (.inl p_out) → x ≠ lift (.inl m_out) →
        x ≠ lift (.inl .de) → x ≠ lift (.inl .di) → x ≠ lift (.inl .mbt) → x ≠ lift (.inl .be) →
        x ≠ lift (.inl mb) → x ≠ lift (.inl ob) →
        (∀ w, x ≠ lift (.inr (.inl w))) → (∀ pv, x ≠ lift (.inr (.inr (pidx, pv)))) →
        (∀ bt : BitV Φ, x ≠ .inl (.bit bt)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
    fun h e => h (hctx.inj e)
  set p_in : ForallV := if b then .p 2 else .p 0
  set p_out : ForallV := if b then .p 3 else .p 1
  set m_out : ForallV := if b then .m 2 else .m 0
  set mb : ForallV := if b then .mb1 else .mb0
  set ob : ForallV := if b then .o1 else .o0
  set pidx : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  set pkind : PortKind := if b then .r1 else .r0
  set pslot : ℕ := if b then s1 else s0
  have hbe_mbt : μ.val (lift (.inl .be)) = lift (.inl .mbt) := by rw [← h_mbt, μ.2]
  have hob_mb : μ.val (lift (.inl ob)) = lift (.inl mb) := by rw [← h_mb, μ.2]
  -- Step 1: {p_in, de} (frees di)
  have hr1u : lift (.inl .de) ∈ qbfPref Φ k (lift (.inl p_in)) ∧
      qbfRank Φ hk (lift (.inl p_in)) (lift (.inl .de)) + k ≤
        qbfRank Φ hk (lift (.inl p_in)) (lift (.inl p_in)) := by
    cases b <;> simp only [p_in, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl (.p 0))) =
          ([lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl (.m 0))] ++ padBlock Φ k 1) ++
            lift (.inl .de) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl (.p 2))) =
          ([lift (.inr (.inr (⟨2, by decide⟩, .out)))] ++ padBlock Φ k 0 ++
            [lift (.inl (.m 1))] ++ padBlock Φ k 1 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 2) ++
            lift (.inl .de) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr1v : qbfRank Φ hk (lift (.inl .de)) (lift (.inl p_in)) + k ≤
      qbfRank Φ hk (lift (.inl .de)) (lift (.inl .di)) := by
    cases b
    · have heq : qbfPref Φ k (lift (.inl .de)) =
          [] ++ lift (.inl (.p 0)) :: (lift (.inl (.p 2)) :: padBlock Φ k 0) ++
            lift (.inl .di) :: padBlock Φ k 1 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
    · have heq : qbfPref Φ k (lift (.inl .de)) =
          [lift (.inl (.p 0))] ++ lift (.inl (.p 2)) :: padBlock Φ k 0 ++
            lift (.inl .di) :: padBlock Φ k 1 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ1, st1, acc1, m1_pin, m1_de, m1_di, eq1⟩ :=
    step_transfer hk hacc h_pin h_de (hne (by simp)) hr1u.1 hr1u.2 hr1v
  -- Step 2: Run body (di -> be)
  have h1_body : ModQuiet (fun w => lift (.inr (.inl w))) μ1 := fun w => by
    rw [eq1 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact hbody_q w
  have h1_bits : BitsAt Φ k a μ1 := fun w idx => by
    rw [eq1 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm]; exact hbits w idx
  have h1_be : μ1.val (lift (.inl .be)) = lift (.inl .mbt) := by
    rw [eq1 _ (hne (by cases b <;> simp [p_in])) (hne (by simp)) (hne (by simp))]; exact hbe_mbt
  obtain ⟨μ2, hr2, acc2, h2_body, h2_bits, m2_di, m2_mbt, m2_be, eq2⟩ :=
    runBody acc1 h1_body h1_bits m1_di h1_be
  -- Step 3: Run read port P pidx (be -> ob)
  have h2_port : ∀ pv, μ2.val (lift (.inr (.inr (pidx, pv)))) = lift (.inr (.inr (pidx, portRest pv))) := fun pv => by
    rw [eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
        eq1 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]
    exact hport_q pv
  have h2_ob : μ2.val (lift (.inl ob)) = lift (.inl mb) := by
    rw [eq2 _ (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob]))
            (fun _ => hne (by simp)) (hctx.ne_bit _),
        eq1 _ (hne (by cases b <;> simp [ob, p_in])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob]))]
    exact hob_mb
  obtain ⟨g, hfg, hgeq⟩ : ∃ g, findPort (compileProg Φ) v pkind pslot = some g ∧
      ∀ pv, lift (.inr (.inr (pidx, pv))) = .inl (.mod (g pv)) := by
    cases b
    · exact hctx.port_spec v .r0 s0 (fun pv => .inr (.inr (⟨0, by decide⟩, pv))) (by simp [findPort])
    · exact hctx.port_spec v .r1 s1 (fun pv => .inr (.inr (⟨1, by decide⟩, pv))) (by simp [findPort])
  have hport_pref : ∀ pv, qbfPref Φ k (lift (.inr (.inr (pidx, pv)))) =
      portPref Φ k (lift (.inl .be)) (lift (.inl ob))
        (portTv Φ k v pkind pslot) (portTu Φ k v pkind pslot)
        (fun pv' => lift (.inr (.inr (pidx, pv')))) pv := fun pv => by
    cases b <;> (rw [hctx.pref]; rfl)
  have hbe_ent : lift (.inr (.inr (pidx, .ent))) ∈ qbfPref Φ k (lift (.inl .be)) ∧
      qbfRank Φ hk (lift (.inl .be)) (lift (.inr (.inr (pidx, .ent)))) + k ≤
        qbfRank Φ hk (lift (.inl .be)) (lift (.inl .be)) := by
    cases b <;> simp only [pidx, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [lift (.inl .mbt)] ++ padBlock Φ k 1 ++
            [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2) ++
            lift (.inr (.inr (⟨0, by decide⟩, .ent))) ::
              (lift (.inr (.inr (⟨1, by decide⟩, .ent))) :: padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [lift (.inl .mbt)] ++ padBlock Φ k 1 ++
            [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2 ++
            [lift (.inr (.inr (⟨0, by decide⟩, .ent)))]) ++
            lift (.inr (.inr (⟨1, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hob_steal : lift (.inr (.inr (pidx, .out))) ∈ qbfPref Φ k (lift (.inl ob)) ∧
      qbfRank Φ hk (lift (.inl ob)) (lift (.inr (.inr (pidx, .out)))) + k ≤
        qbfRank Φ hk (lift (.inl ob)) (lift (.inl mb)) := by
    cases b <;> simp only [pidx, ob, mb, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl .o0)) =
          [] ++ lift (.inr (.inr (⟨0, by decide⟩, .out))) :: padBlock Φ k 0 ++
            lift (.inl .mb0) :: (padBlock Φ k 1 ++ lift (.inl (.p 1)) :: padBlock Φ k 2) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl .o1)) =
          [] ++ lift (.inr (.inr (⟨1, by decide⟩, .out))) :: padBlock Φ k 0 ++
            lift (.inl .mb1) :: (padBlock Φ k 1 ++ lift (.inl (.p 3)) :: padBlock Φ k 2) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)⟩
  have hmb_hand : lift (.inl .be) ∈ qbfPref Φ k (lift (.inl mb)) ∧
      qbfRank Φ hk (lift (.inl mb)) (lift (.inl .be)) + k ≤
        qbfRank Φ hk (lift (.inl mb)) (lift (.inl mb)) ∧
      qbfRank Φ hk (lift (.inl .be)) (lift (.inl mb)) + k ≤
        qbfRank Φ hk (lift (.inl .be)) (lift (.inr (.inr (pidx, .ent)))) := by
    cases b <;> simp only [pidx, mb, Bool.false_eq_true, ↓reduceIte]
    · have hm : qbfPref Φ k (lift (.inl .mb0)) =
          [lift (.inl .o0)] ++ lift (.inl .be) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      have hb : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [lift (.inl .mbt)] ++ padBlock Φ k 1) ++
            lift (.inl .mb0) :: (lift (.inl .mb1) :: padBlock Φ k 2) ++
            lift (.inr (.inr (⟨0, by decide⟩, .ent))) ::
              (lift (.inr (.inr (⟨1, by decide⟩, .ent))) :: padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
             qbfRank_gap_pair hk hb (by simp [padBlock_length]; omega)⟩
    · have hm : qbfPref Φ k (lift (.inl .mb1)) =
          [lift (.inl .o1)] ++ lift (.inl .be) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      have hb : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [lift (.inl .mbt)] ++ padBlock Φ k 1 ++
            [lift (.inl .mb0)]) ++
            lift (.inl .mb1) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (⟨0, by decide⟩, .ent)))]) ++
            lift (.inr (.inr (⟨1, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
             qbfRank_gap_pair hk hb (by simp [padBlock_length]; omega)⟩
  have hsem_p : ModSucceeds (.port v pkind pslot) a a := by
    cases b <;> exact ⟨ha_v, rfl⟩
  obtain ⟨μ3, hr3, acc3, h3_port, h3_bits, m3_be, m3_mb, m3_ob, eq3⟩ :=
    port_exec_and_unwind hk
      (fun _ _ h => by have := hctx.inj h; injection this with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
      hport_pref
      (fun _ => hne (by simp)) (fun _ => hne (by simp)) (fun _ => hne (by simp))
      (fun pv bt => hctx.ne_bit (.inr (.inr (pidx, pv))) bt)
      (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [mb])) (hne (by cases b <;> simp [ob, mb]))
      (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _)
      hfg hgeq hbe_ent hob_steal hmb_hand hsem_p acc2 h2_port h2_bits m2_be h2_ob
  -- Step 4: {ob, p_out} (frees m_out)
  have h3_pout : μ3.val (lift (.inl p_out)) = lift (.inl m_out) := by
    rw [eq3 _ (hne (by cases b <;> simp [p_out])) (hne (by cases b <;> simp [p_out, ob]))
            (hne (by cases b <;> simp [p_out, mb])) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
        eq2 _ (hne (by cases b <;> simp [p_out])) (hne (by cases b <;> simp [p_out]))
            (hne (by cases b <;> simp [p_out])) (fun _ => hne (by simp)) (hctx.ne_bit _),
        eq1 _ (hne (by cases b <;> simp [p_out, p_in])) (hne (by cases b <;> simp [p_out]))
            (hne (by cases b <;> simp [p_out]))]
    exact h_pout
  have hr4u : lift (.inl p_out) ∈ qbfPref Φ k (lift (.inl ob)) ∧
      qbfRank Φ hk (lift (.inl ob)) (lift (.inl p_out)) + k ≤
        qbfRank Φ hk (lift (.inl ob)) (lift (.inl ob)) := by
    cases b <;> simp only [p_out, ob, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl .o0)) =
          ([lift (.inr (.inr (⟨0, by decide⟩, .out)))] ++ padBlock Φ k 0 ++ [lift (.inl .mb0)] ++ padBlock Φ k 1) ++
            lift (.inl (.p 1)) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl .o1)) =
          ([lift (.inr (.inr (⟨1, by decide⟩, .out)))] ++ padBlock Φ k 0 ++ [lift (.inl .mb1)] ++ padBlock Φ k 1) ++
            lift (.inl (.p 3)) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr4v : qbfRank Φ hk (lift (.inl p_out)) (lift (.inl ob)) + k ≤
      qbfRank Φ hk (lift (.inl p_out)) (lift (.inl m_out)) := by
    cases b
    · have heq : qbfPref Φ k (lift (.inl (.p 1))) =
          [] ++ lift (.inl .o0) :: padBlock Φ k 0 ++
            lift (.inl (.m 0)) :: (padBlock Φ k 1 ++ [lift (.inl (.m 1))] ++ padBlock Φ k 2 ++
              [lift (.inr (.inr (⟨2, by decide⟩, .ent)))] ++ padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
    · have heq : qbfPref Φ k (lift (.inl (.p 3))) =
          [] ++ lift (.inl .o1) :: padBlock Φ k 0 ++
            lift (.inl (.m 2)) :: (padBlock Φ k 1 ++ [lift (.inl (.m 3))] ++ padBlock Φ k 2 ++
              [lift (.inr (.inr (⟨3, by decide⟩, .ent)))] ++ padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ4, st4, acc4, m4_ob, m4_pout, m4_mout, eq4⟩ :=
    step_transfer hk acc3 m3_ob h3_pout (hne (by cases b <;> simp [m_out, p_out])) hr4u.1 hr4u.2 hr4v
  -- Step 5: {m_out, p_in} (frees de)
  have h4_pin : μ4.val (lift (.inl p_in)) = lift (.inl .de) := by
    rw [eq4 _ (hne (by cases b <;> simp [p_in, ob])) (hne (by cases b <;> simp [p_in, p_out]))
            (hne (by cases b <;> simp [p_in, m_out])),
        eq3 _ (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in, ob]))
            (hne (by cases b <;> simp [p_in, mb])) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
        eq2 _ (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in]))
            (hne (by cases b <;> simp [p_in])) (fun _ => hne (by simp)) (hctx.ne_bit _)]
    exact m1_pin
  have hr5u : lift (.inl p_in) ∈ qbfPref Φ k (lift (.inl m_out)) ∧
      qbfRank Φ hk (lift (.inl m_out)) (lift (.inl p_in)) + k ≤
        qbfRank Φ hk (lift (.inl m_out)) (lift (.inl m_out)) := by
    cases b <;> simp only [p_in, m_out, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl (.m 0))) =
          [lift (.inl (.p 1))] ++ lift (.inl (.p 0)) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl (.m 2))) =
          [lift (.inl (.p 3))] ++ lift (.inl (.p 2)) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr5v : qbfRank Φ hk (lift (.inl p_in)) (lift (.inl m_out)) + k ≤
      qbfRank Φ hk (lift (.inl p_in)) (lift (.inl .de)) := by
    cases b
    · have heq : qbfPref Φ k (lift (.inl (.p 0))) =
          ([lift (.inl .ent)] ++ padBlock Φ k 0) ++
            lift (.inl (.m 0)) :: padBlock Φ k 1 ++ lift (.inl .de) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
    · have heq : qbfPref Φ k (lift (.inl (.p 2))) =
          ([lift (.inr (.inr (⟨2, by decide⟩, .out)))] ++ padBlock Φ k 0 ++
            [lift (.inl (.m 1))] ++ padBlock Φ k 1) ++
            lift (.inl (.m 2)) :: padBlock Φ k 2 ++ lift (.inl .de) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ5, st5, acc5, m5_mout, m5_pin, m5_de, eq5⟩ :=
    step_transfer hk acc4 m4_mout h4_pin (hne (by cases b <;> simp [p_in])) hr5u.1 hr5u.2 hr5v
  -- Step 6: {de, di} (frees mbt)
  have h5_di : μ5.val (lift (.inl .di)) = lift (.inl .mbt) := by
    rw [eq5 _ (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [p_in])) (hne (by simp)),
        eq4 _ (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out])) (hne (by cases b <;> simp [m_out])),
        eq3 _ (hne (by simp)) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [mb]))
            (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
    exact m2_di
  have hr6u : lift (.inl .di) ∈ qbfPref Φ k (lift (.inl .de)) ∧
      qbfRank Φ hk (lift (.inl .de)) (lift (.inl .di)) + k ≤
        qbfRank Φ hk (lift (.inl .de)) (lift (.inl .de)) := by
    have heq : qbfPref Φ k (lift (.inl .de)) =
        ([lift (.inl (.p 0)), lift (.inl (.p 2))] ++ padBlock Φ k 0) ++ lift (.inl .di) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr6v : qbfRank Φ hk (lift (.inl .di)) (lift (.inl .de)) + k ≤
      qbfRank Φ hk (lift (.inl .di)) (lift (.inl .mbt)) := by
    have heq : qbfPref Φ k (lift (.inl .di)) =
        [] ++ lift (.inl .de) :: padBlock Φ k 0 ++
          lift (.inl .mbt) :: (padBlock Φ k 1 ++ lift (.inr (.inl (ModV.ent body))) :: padBlock Φ k 2) := by
      rw [hctx.pref]; simp [modPref, List.append_assoc]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ6, st6, acc6, m6_de, m6_di, m6_mbt, eq6⟩ :=
    step_transfer hk acc5 m5_de h5_di (hne (by simp)) hr6u.1 hr6u.2 hr6v
  -- Step 7: {mbt, be} (frees mb)
  have h6_be : μ6.val (lift (.inl .be)) = lift (.inl mb) := by
    rw [eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [p_in])) (hne (by simp)),
        eq4 _ (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out])) (hne (by cases b <;> simp [m_out]))]
    exact m3_be
  have hr7u : lift (.inl .be) ∈ qbfPref Φ k (lift (.inl .mbt)) ∧
      qbfRank Φ hk (lift (.inl .mbt)) (lift (.inl .be)) + k ≤
        qbfRank Φ hk (lift (.inl .mbt)) (lift (.inl .mbt)) := by
    have heq : qbfPref Φ k (lift (.inl .mbt)) =
        [] ++ lift (.inl .be) :: (lift (.inl .di) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp [modPref]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr7v : qbfRank Φ hk (lift (.inl .be)) (lift (.inl .mbt)) + k ≤
      qbfRank Φ hk (lift (.inl .be)) (lift (.inl mb)) := by
    cases b
    · have heq : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) ++
            lift (.inl .mbt) :: padBlock Φ k 1 ++
            lift (.inl .mb0) :: (lift (.inl .mb1) :: padBlock Φ k 2 ++
              [lift (.inr (.inr (⟨0, by decide⟩, .ent))), lift (.inr (.inr (⟨1, by decide⟩, .ent)))] ++
              padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
    · have heq : qbfPref Φ k (lift (.inl .be)) =
          ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) ++
            lift (.inl .mbt) :: (padBlock Φ k 1 ++ [lift (.inl .mb0)]) ++
            lift (.inl .mb1) :: (padBlock Φ k 2 ++
              [lift (.inr (.inr (⟨0, by decide⟩, .ent))), lift (.inr (.inr (⟨1, by decide⟩, .ent)))] ++
              padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ7, st7, acc7, m7_mbt, m7_be, m7_mb, eq7⟩ :=
    step_transfer hk acc6 m6_mbt h6_be (hne (by cases b <;> simp [mb])) hr7u.1 hr7u.2 hr7v
  -- Step 8: {mb, ob} (frees p_out)
  have h7_ob : μ7.val (lift (.inl ob)) = lift (.inl p_out) := by
    rw [eq7 _ (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob, mb])),
        eq6 _ (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [ob])),
        eq5 _ (hne (by cases b <;> simp [ob, m_out])) (hne (by cases b <;> simp [ob, p_in])) (hne (by cases b <;> simp [ob]))]
    exact m4_ob
  have hr8u : lift (.inl ob) ∈ qbfPref Φ k (lift (.inl mb)) ∧
      qbfRank Φ hk (lift (.inl mb)) (lift (.inl ob)) + k ≤
        qbfRank Φ hk (lift (.inl mb)) (lift (.inl mb)) := by
    cases b <;> simp only [ob, mb, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl .mb0)) =
          [] ++ lift (.inl .o0) :: (lift (.inl .be) :: padBlock Φ k 0) := by
        rw [hctx.pref]; simp [modPref]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl .mb1)) =
          [] ++ lift (.inl .o1) :: (lift (.inl .be) :: padBlock Φ k 0) := by
        rw [hctx.pref]; simp [modPref]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr8v : qbfRank Φ hk (lift (.inl ob)) (lift (.inl mb)) + k ≤
      qbfRank Φ hk (lift (.inl ob)) (lift (.inl p_out)) := by
    cases b
    · have heq : qbfPref Φ k (lift (.inl .o0)) =
          ([lift (.inr (.inr (⟨0, by decide⟩, .out)))] ++ padBlock Φ k 0) ++
            lift (.inl .mb0) :: padBlock Φ k 1 ++ lift (.inl (.p 1)) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
    · have heq : qbfPref Φ k (lift (.inl .o1)) =
          ([lift (.inr (.inr (⟨1, by decide⟩, .out)))] ++ padBlock Φ k 0) ++
            lift (.inl .mb1) :: padBlock Φ k 1 ++ lift (.inl (.p 3)) :: padBlock Φ k 2 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ8, st8, acc8, m8_mb, m8_ob, m8_pout, eq8⟩ :=
    step_transfer hk acc7 m7_mb h7_ob (hne (by cases b <;> simp [p_out, ob])) hr8u.1 hr8u.2 hr8v
  refine ⟨μ8,
    Relation.ReflTransGen.head st1
      (Relation.ReflTransGen.trans hr2
        (Relation.ReflTransGen.trans hr3
          (Relation.ReflTransGen.head st4
            (Relation.ReflTransGen.head st5
              (Relation.ReflTransGen.head st6
                (Relation.ReflTransGen.head st7
                  (Relation.ReflTransGen.head st8 Relation.ReflTransGen.refl))))))),
    acc8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m8_mb, m8_ob, ?_, ?_, m8_pout, ?_⟩
  · intro w
    rw [eq8 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
    exact h2_body w
  · intro pv
    rw [eq8 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq7 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]
    exact h3_port pv
  · intro w idx
    rw [eq8 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq7 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq6 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq5 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm,
        eq4 _ (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm]
    exact h3_bits w idx
  · rw [eq8 _ (hne (by cases b <;> simp [mb])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out])),
        eq7 _ (hne (by simp)) (hne (by simp)) (hne (by cases b <;> simp [mb]))]; exact m6_de
  · rw [eq8 _ (hne (by cases b <;> simp [mb])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out])),
        eq7 _ (hne (by simp)) (hne (by simp)) (hne (by cases b <;> simp [mb]))]; exact m6_di
  · rw [eq8 _ (hne (by cases b <;> simp [mb])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out]))]; exact m7_mbt
  · rw [eq8 _ (hne (by cases b <;> simp [mb])) (hne (by cases b <;> simp [ob])) (hne (by cases b <;> simp [p_out]))]; exact m7_be
  · rw [eq8 _ (hne (by cases b <;> simp [p_in, mb])) (hne (by cases b <;> simp [p_in, ob])) (hne (by cases b <;> simp [p_in, p_out])),
        eq7 _ (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in, mb])),
        eq6 _ (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in])) (hne (by cases b <;> simp [p_in]))]; exact m5_pin
  · rw [eq8 _ (hne (by cases b <;> simp [m_out, mb])) (hne (by cases b <;> simp [m_out, ob])) (hne (by cases b <;> simp [m_out, p_out])),
        eq7 _ (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [m_out, mb])),
        eq6 _ (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [m_out])) (hne (by cases b <;> simp [m_out]))]; exact m5_mout
  · intro x hpin hpout hmout hde hdi hmbt hbe hmb hob hbd hpv hbt
    rw [eq8 x hmb hob hpout, eq7 x hmbt hbe hmb, eq6 x hde hdi hmbt, eq5 x hmout hpin hde,
        eq4 x hob hpout hmout, eq3 x hbe hob hmb hpv (fun idx => hbt ⟨v, idx⟩),
        eq2 x hdi hbe hmbt hbd hbt, eq1 x hpin hde hdi]

/-- Single flip-port run inside `forallVar`: when `b = false`, runs `P 2` (`f01`, `p 1 → p 2`,
setting `a v := true`); when `b = true`, runs `P 3` (`f10`, `p 3 → p 4`, setting `a v := false`). -/
theorem forall_flip_run {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (b : Bool)
    {a : Fin Φ.qprefix.length → Bool}
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hport_q : ∀ pv, μ.val (lift (.inr (.inr (if b then ⟨3, by decide⟩ else ⟨2, by decide⟩, pv)))) =
      lift (.inr (.inr (if b then ⟨3, by decide⟩ else ⟨2, by decide⟩, portRest pv))))
    (hbits : BitsAt Φ k a μ)
    (h_pin : μ.val (lift (.inl (if b then .p 3 else .p 1))) = lift (.inl (if b then .p 3 else .p 1)))
    (h_pout : μ.val (lift (.inl (if b then .p 4 else .p 2))) = lift (.inl (if b then .m 3 else .m 1))) :
    let p_in : ForallV := if b then .p 3 else .p 1
    let p_out : ForallV := if b then .p 4 else .p 2
    let m_out : ForallV := if b then .m 3 else .m 1
    let pidx : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      (∀ pv, μ'.val (lift (.inr (.inr (pidx, pv)))) = lift (.inr (.inr (pidx, portRest pv)))) ∧
      BitsAt Φ k (Function.update a v (!b)) μ' ∧
      μ'.val (lift (.inl p_in)) = lift (.inl m_out) ∧
      μ'.val (lift (.inl m_out)) = lift (.inl p_in) ∧
      μ'.val (lift (.inl p_out)) = lift (.inl p_out) ∧
      ∀ x, x ≠ lift (.inl p_in) → x ≠ lift (.inl p_out) → x ≠ lift (.inl m_out) →
        (∀ pv, x ≠ lift (.inr (.inr (pidx, pv)))) →
        (∀ idx : Fin (bitLen Φ v), x ≠ .inl (.bit ⟨v, idx⟩)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
    fun h e => h (hctx.inj e)
  set p_in : ForallV := if b then .p 3 else .p 1
  set p_out : ForallV := if b then .p 4 else .p 2
  set m_out : ForallV := if b then .m 3 else .m 1
  set pidx : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  set pkind : PortKind := if b then .f10 else .f01
  obtain ⟨g, hfg, hgeq⟩ : ∃ g, findPort (compileProg Φ) v pkind 0 = some g ∧
      ∀ pv, lift (.inr (.inr (pidx, pv))) = .inl (.mod (g pv)) := by
    cases b
    · exact hctx.port_spec v .f01 0 (fun pv => .inr (.inr (⟨2, by decide⟩, pv))) (by simp [findPort])
    · exact hctx.port_spec v .f10 0 (fun pv => .inr (.inr (⟨3, by decide⟩, pv))) (by simp [findPort])
  have hport_pref : ∀ pv, qbfPref Φ k (lift (.inr (.inr (pidx, pv)))) =
      portPref Φ k (lift (.inl p_in)) (lift (.inl p_out))
        (portTv Φ k v pkind 0) (portTu Φ k v pkind 0)
        (fun pv' => lift (.inr (.inr (pidx, pv')))) pv := fun pv => by
    cases b <;> (rw [hctx.pref]; rfl)
  have hcal_ent : lift (.inr (.inr (pidx, .ent))) ∈ qbfPref Φ k (lift (.inl p_in)) ∧
      qbfRank Φ hk (lift (.inl p_in)) (lift (.inr (.inr (pidx, .ent)))) + k ≤
        qbfRank Φ hk (lift (.inl p_in)) (lift (.inl p_in)) := by
    cases b <;> simp only [p_in, pidx, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl (.p 1))) =
          ([lift (.inl .o0)] ++ padBlock Φ k 0 ++ [lift (.inl (.m 0))] ++ padBlock Φ k 1 ++
            [lift (.inl (.m 1))] ++ padBlock Φ k 2) ++
            lift (.inr (.inr (⟨2, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl (.p 3))) =
          ([lift (.inl .o1)] ++ padBlock Φ k 0 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 1 ++
            [lift (.inl (.m 3))] ++ padBlock Φ k 2) ++
            lift (.inr (.inr (⟨3, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hret_steal : lift (.inr (.inr (pidx, .out))) ∈ qbfPref Φ k (lift (.inl p_out)) ∧
      qbfRank Φ hk (lift (.inl p_out)) (lift (.inr (.inr (pidx, .out)))) + k ≤
        qbfRank Φ hk (lift (.inl p_out)) (lift (.inl m_out)) := by
    cases b <;> simp only [p_out, m_out, pidx, Bool.false_eq_true, ↓reduceIte]
    · have heq : qbfPref Φ k (lift (.inl (.p 2))) =
          [] ++ lift (.inr (.inr (⟨2, by decide⟩, .out))) :: padBlock Φ k 0 ++
            lift (.inl (.m 1)) :: (padBlock Φ k 1 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 2 ++
              [lift (.inl .de)] ++ padBlock Φ k 3) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)⟩
    · have heq : qbfPref Φ k (lift (.inl (.p 4))) =
          [] ++ lift (.inr (.inr (⟨3, by decide⟩, .out))) :: padBlock Φ k 0 ++
            lift (.inl (.m 3)) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [heq]; simp, qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)⟩
  have hhand : lift (.inl p_in) ∈ qbfPref Φ k (lift (.inl m_out)) ∧
      qbfRank Φ hk (lift (.inl m_out)) (lift (.inl p_in)) + k ≤
        qbfRank Φ hk (lift (.inl m_out)) (lift (.inl m_out)) ∧
      qbfRank Φ hk (lift (.inl p_in)) (lift (.inl m_out)) + k ≤
        qbfRank Φ hk (lift (.inl p_in)) (lift (.inr (.inr (pidx, .ent)))) := by
    cases b <;> simp only [p_in, m_out, pidx, Bool.false_eq_true, ↓reduceIte]
    · have hm : qbfPref Φ k (lift (.inl (.m 1))) =
          [lift (.inl (.p 2))] ++ lift (.inl (.p 1)) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      have hp : qbfPref Φ k (lift (.inl (.p 1))) =
          ([lift (.inl .o0)] ++ padBlock Φ k 0 ++ [lift (.inl (.m 0))] ++ padBlock Φ k 1) ++
            lift (.inl (.m 1)) :: padBlock Φ k 2 ++
            lift (.inr (.inr (⟨2, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
             qbfRank_gap_pair hk hp (by simp [padBlock_length]; omega)⟩
    · have hm : qbfPref Φ k (lift (.inl (.m 3))) =
          [lift (.inl (.p 4))] ++ lift (.inl (.p 3)) :: padBlock Φ k 0 := by
        rw [hctx.pref]; simp [modPref]
      have hp : qbfPref Φ k (lift (.inl (.p 3))) =
          ([lift (.inl .o1)] ++ padBlock Φ k 0 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 1) ++
            lift (.inl (.m 3)) :: padBlock Φ k 2 ++
            lift (.inr (.inr (⟨3, by decide⟩, .ent))) :: padBlock Φ k 3 := by
        rw [hctx.pref]; simp [modPref, List.append_assoc]
      exact ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
             qbfRank_gap_pair hk hp (by simp [padBlock_length]; omega)⟩
  have hsem : ModSucceeds (.port v pkind 0) a (Function.update a v (!b)) := by
    cases b <;> rfl
  exact port_exec_and_unwind hk
    (fun _ _ h => by have := hctx.inj h; injection this with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
    hport_pref
    (fun _ => hne (by simp)) (fun _ => hne (by simp)) (fun _ => hne (by simp))
    (fun pv bt => hctx.ne_bit (.inr (.inr (pidx, pv))) bt)
    (hne (by cases b <;> simp [p_in, p_out]))
    (hne (by cases b <;> simp [p_in, m_out]))
    (hne (by cases b <;> simp [p_out, m_out]))
    (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _)
    hfg hgeq hcal_ent hret_steal hhand hsem hacc hport_q hbits h_pin h_pout

/-- Exit, caller handover, and 5-step outer unwinding of `forallVar` from `p 4` single. -/
theorem forall_outer_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret m_cal : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal) (hm_ne : ∀ u, lift u ≠ m_cal)
    (hret_steal : lift (.inl (.p 4)) ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift (.inl (.p 4))) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift (.inl .ent)))
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (h_ent : μ.val (lift (.inl .ent)) = caller)
    (h_p0 : μ.val (lift (.inl (.p 0))) = lift (.inl (.m 0)))
    (h_p1 : μ.val (lift (.inl (.p 1))) = lift (.inl (.m 1)))
    (h_p2 : μ.val (lift (.inl (.p 2))) = lift (.inl (.m 2)))
    (h_p3 : μ.val (lift (.inl (.p 3))) = lift (.inl (.m 3)))
    (h_p4 : μ.val (lift (.inl (.p 4))) = lift (.inl (.p 4)))
    (h_ret : μ.val ret = m_cal) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      μ'.val (lift (.inl .ent)) = lift (.inl (.p 0)) ∧
      μ'.val (lift (.inl (.p 0))) = lift (.inl .ent) ∧
      μ'.val (lift (.inl (.m 0))) = lift (.inl (.p 1)) ∧
      μ'.val (lift (.inl (.p 1))) = lift (.inl (.m 0)) ∧
      μ'.val (lift (.inl (.m 1))) = lift (.inl (.p 2)) ∧
      μ'.val (lift (.inl (.p 2))) = lift (.inl (.m 1)) ∧
      μ'.val (lift (.inl (.m 2))) = lift (.inl (.p 3)) ∧
      μ'.val (lift (.inl (.p 3))) = lift (.inl (.m 2)) ∧
      μ'.val (lift (.inl (.m 3))) = lift (.inl (.p 4)) ∧
      μ'.val (lift (.inl (.p 4))) = lift (.inl (.m 3)) ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal →
        x ≠ lift (.inl .ent) → x ≠ lift (.inl (.p 0)) → x ≠ lift (.inl (.m 0)) →
        x ≠ lift (.inl (.p 1)) → x ≠ lift (.inl (.m 1)) → x ≠ lift (.inl (.p 2)) →
        x ≠ lift (.inl (.m 2)) → x ≠ lift (.inl (.p 3)) → x ≠ lift (.inl (.m 3)) →
        x ≠ lift (.inl (.p 4)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
    fun h e => h (hctx.inj e)
  have hcal_ent : μ.val caller = lift (.inl .ent) := by rw [← h_ent, μ.2]
  -- Step 1: {p 4, ret} (frees m_cal)
  have hr1u : ret ∈ qbfPref Φ k (lift (.inl (.p 4))) ∧
      qbfRank Φ hk (lift (.inl (.p 4))) ret + k ≤
        qbfRank Φ hk (lift (.inl (.p 4))) (lift (.inl (.p 4))) := by
    have heq : qbfPref Φ k (lift (.inl (.p 4))) =
        ([lift (.inr (.inr (3, .out)))] ++ padBlock Φ k 0 ++
          [lift (.inl (.m 3))] ++ padBlock Φ k 1) ++ ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  obtain ⟨μ1, st1, acc1, m1_p4, m1_ret, m1_m, eq1⟩ :=
    step_transfer hk hacc h_p4 h_ret hrm.symm hr1u.1 hr1u.2 hret_steal.2
  -- Step 2: {m_cal, caller} (frees ent)
  have h1_cal : μ1.val caller = lift (.inl .ent) := by
    rw [eq1 _ (hctx.ne_caller _).symm hctx.caller_ne_ret hcm]; exact hcal_ent
  obtain ⟨μ2, st2, acc2, m2_m, m2_cal, m2_ent, eq2⟩ :=
    step_transfer hk acc1 m1_m h1_cal (hctx.ne_caller _) hhand.1 hhand.2.1 hhand.2.2
  -- Step 3: {ent, p 0} (frees m 0)
  have h2_p0 : μ2.val (lift (.inl (.p 0))) = lift (.inl (.m 0)) := by
    rw [eq2 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq1 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]; exact h_p0
  have hr3u : lift (.inl (.p 0)) ∈ qbfPref Φ k (lift (.inl .ent)) ∧
      qbfRank Φ hk (lift (.inl .ent)) (lift (.inl (.p 0))) + k ≤
        qbfRank Φ hk (lift (.inl .ent)) (lift (.inl .ent)) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        ([caller] ++ padBlock Φ k 0) ++ lift (.inl (.p 0)) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr3v : qbfRank Φ hk (lift (.inl (.p 0))) (lift (.inl .ent)) + k ≤
      qbfRank Φ hk (lift (.inl (.p 0))) (lift (.inl (.m 0))) := by
    have heq : qbfPref Φ k (lift (.inl (.p 0))) =
        [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++
          lift (.inl (.m 0)) :: (padBlock Φ k 1 ++ [lift (.inl .de)] ++ padBlock Φ k 2) := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ3, st3, acc3, m3_ent, m3_p0, m3_m0, eq3⟩ :=
    step_transfer hk acc2 m2_ent h2_p0 (hne (by simp)) hr3u.1 hr3u.2 hr3v
  -- Step 4: {m 0, p 1} (frees m 1)
  have h3_p1 : μ3.val (lift (.inl (.p 1))) = lift (.inl (.m 1)) := by
    rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq2 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq1 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]; exact h_p1
  have hr4u : lift (.inl (.p 1)) ∈ qbfPref Φ k (lift (.inl (.m 0))) ∧
      qbfRank Φ hk (lift (.inl (.m 0))) (lift (.inl (.p 1))) + k ≤
        qbfRank Φ hk (lift (.inl (.m 0))) (lift (.inl (.m 0))) := by
    have heq : qbfPref Φ k (lift (.inl (.m 0))) =
        [] ++ lift (.inl (.p 1)) :: (lift (.inl (.p 0)) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]; rfl
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr4v : qbfRank Φ hk (lift (.inl (.p 1))) (lift (.inl (.m 0))) + k ≤
      qbfRank Φ hk (lift (.inl (.p 1))) (lift (.inl (.m 1))) := by
    have heq : qbfPref Φ k (lift (.inl (.p 1))) =
        ([lift (.inl .o0)] ++ padBlock Φ k 0) ++ lift (.inl (.m 0)) :: padBlock Φ k 1 ++
          lift (.inl (.m 1)) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (2, .ent)))] ++ padBlock Φ k 3) := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ4, st4, acc4, m4_m0, m4_p1, m4_m1, eq4⟩ :=
    step_transfer hk acc3 m3_m0 h3_p1 (hne (by simp)) hr4u.1 hr4u.2 hr4v
  -- Step 5: {m 1, p 2} (frees m 2)
  have h4_p2 : μ4.val (lift (.inl (.p 2))) = lift (.inl (.m 2)) := by
    rw [eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq2 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq1 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]; exact h_p2
  have hr5u : lift (.inl (.p 2)) ∈ qbfPref Φ k (lift (.inl (.m 1))) ∧
      qbfRank Φ hk (lift (.inl (.m 1))) (lift (.inl (.p 2))) + k ≤
        qbfRank Φ hk (lift (.inl (.m 1))) (lift (.inl (.m 1))) := by
    have heq : qbfPref Φ k (lift (.inl (.m 1))) =
        [] ++ lift (.inl (.p 2)) :: (lift (.inl (.p 1)) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]; rfl
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr5v : qbfRank Φ hk (lift (.inl (.p 2))) (lift (.inl (.m 1))) + k ≤
      qbfRank Φ hk (lift (.inl (.p 2))) (lift (.inl (.m 2))) := by
    have heq : qbfPref Φ k (lift (.inl (.p 2))) =
        ([lift (.inr (.inr (2, .out)))] ++ padBlock Φ k 0) ++
          lift (.inl (.m 1)) :: padBlock Φ k 1 ++
          lift (.inl (.m 2)) :: (padBlock Φ k 2 ++ [lift (.inl .de)] ++ padBlock Φ k 3) := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ5, st5, acc5, m5_m1, m5_p2, m5_m2, eq5⟩ :=
    step_transfer hk acc4 m4_m1 h4_p2 (hne (by simp)) hr5u.1 hr5u.2 hr5v
  -- Step 6: {m 2, p 3} (frees m 3)
  have h5_p3 : μ5.val (lift (.inl (.p 3))) = lift (.inl (.m 3)) := by
    rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq2 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp)),
        eq1 _ (hne (by simp)) (hctx.ne_ret _) (hm_ne _)]; exact h_p3
  have hr6u : lift (.inl (.p 3)) ∈ qbfPref Φ k (lift (.inl (.m 2))) ∧
      qbfRank Φ hk (lift (.inl (.m 2))) (lift (.inl (.p 3))) + k ≤
        qbfRank Φ hk (lift (.inl (.m 2))) (lift (.inl (.m 2))) := by
    have heq : qbfPref Φ k (lift (.inl (.m 2))) =
        [] ++ lift (.inl (.p 3)) :: (lift (.inl (.p 2)) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]; rfl
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr6v : qbfRank Φ hk (lift (.inl (.p 3))) (lift (.inl (.m 2))) + k ≤
      qbfRank Φ hk (lift (.inl (.p 3))) (lift (.inl (.m 3))) := by
    have heq : qbfPref Φ k (lift (.inl (.p 3))) =
        ([lift (.inl .o1)] ++ padBlock Φ k 0) ++ lift (.inl (.m 2)) :: padBlock Φ k 1 ++
          lift (.inl (.m 3)) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (3, .ent)))] ++ padBlock Φ k 3) := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ6, st6, acc6, m6_m2, m6_p3, m6_m3, eq6⟩ :=
    step_transfer hk acc5 m5_m2 h5_p3 (hne (by simp)) hr6u.1 hr6u.2 hr6v
  -- Step 7: {m 3, p 4} (frees ret)
  have h6_p4 : μ6.val (lift (.inl (.p 4))) = ret := by
    rw [eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq2 _ (hm_ne _) (hctx.ne_caller _) (hne (by simp))]; exact m1_p4
  have hr7u : lift (.inl (.p 4)) ∈ qbfPref Φ k (lift (.inl (.m 3))) ∧
      qbfRank Φ hk (lift (.inl (.m 3))) (lift (.inl (.p 4))) + k ≤
        qbfRank Φ hk (lift (.inl (.m 3))) (lift (.inl (.m 3))) := by
    have heq : qbfPref Φ k (lift (.inl (.m 3))) =
        [] ++ lift (.inl (.p 4)) :: (lift (.inl (.p 3)) :: padBlock Φ k 0) := by
      rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]; rfl
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hr7v : qbfRank Φ hk (lift (.inl (.p 4))) (lift (.inl (.m 3))) + k ≤
      qbfRank Φ hk (lift (.inl (.p 4))) ret := by
    have heq : qbfPref Φ k (lift (.inl (.p 4))) =
        ([lift (.inr (.inr (3, .out)))] ++ padBlock Φ k 0) ++
          lift (.inl (.m 3)) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2 := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ7, st7, acc7, m7_m3, m7_p4, m7_ret, eq7⟩ :=
    step_transfer hk acc6 m6_m3 h6_p4 (hctx.ne_ret _).symm hr7u.1 hr7u.2 hr7v
  refine ⟨μ7,
    Relation.ReflTransGen.head st1
      (Relation.ReflTransGen.head st2
        (Relation.ReflTransGen.head st3
          (Relation.ReflTransGen.head st4
            (Relation.ReflTransGen.head st5
              (Relation.ReflTransGen.head st6
                (Relation.ReflTransGen.head st7 Relation.ReflTransGen.refl)))))),
    acc7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m7_m3, m7_p4, ?_, ?_, m7_ret, ?_⟩
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m3_ent
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m3_p0
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m4_m0
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp)),
        eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m4_p1
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m5_m1
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _),
        eq6 _ (hne (by simp)) (hne (by simp)) (hne (by simp))]; exact m5_p2
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m6_m2
  · rw [eq7 _ (hne (by simp)) (hne (by simp)) (hctx.ne_ret _)]; exact m6_p3
  · rw [eq7 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm hctx.caller_ne_ret,
        eq6 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm,
        eq5 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm,
        eq4 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm,
        eq3 _ (hctx.ne_caller _).symm (hctx.ne_caller _).symm (hctx.ne_caller _).symm]; exact m2_cal
  · rw [eq7 _ (hm_ne _).symm (hm_ne _).symm hrm.symm,
        eq6 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq5 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq4 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm,
        eq3 _ (hm_ne _).symm (hm_ne _).symm (hm_ne _).symm]; exact m2_m
  · intro x hxc hxr hxm hxe hp0 hm0 hp1 hm1 hp2 hm2 hp3 hm3 hp4
    rw [eq7 x hm3 hp4 hxr, eq6 x hm2 hp3 hm3, eq5 x hm1 hp2 hm2,
        eq4 x hm0 hp1 hm1, eq3 x hxe hp0 hm0, eq2 x hxm hxc hxe, eq1 x hp4 hxr hxm]

/-- Full execution and clean unwinding of `forallVar v s0 s1 body` given witnesses for `body`
at `a` (with `a v = false`) and at `Function.update a v true`. -/
theorem forall_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret m_cal : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hcm : caller ≠ m_cal) (hrm : ret ≠ m_cal) (hm_ne : ∀ u, lift u ≠ m_cal)
    (hcb : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hrb : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hmb : ∀ b : BitV Φ, m_cal ≠ .inl (.bit b))
    (hcal_ent : lift (.inl .ent) ∈ qbfPref Φ k caller ∧
      qbfRank Φ hk caller (lift (.inl .ent)) + k ≤ qbfRank Φ hk caller caller)
    (hret_steal : lift (.inl (.p 4)) ∈ qbfPref Φ k ret ∧
      qbfRank Φ hk ret (lift (.inl (.p 4))) + k ≤ qbfRank Φ hk ret m_cal)
    (hhand : caller ∈ qbfPref Φ k m_cal ∧
      qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
      qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift (.inl .ent)))
    {a : Fin Φ.qprefix.length → Bool} (hav : a v = false)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hquiet : ModQuiet lift μ)
    (hbits : BitsAt Φ k a μ)
    (h_cal : μ.val caller = caller)
    (h_ret : μ.val ret = m_cal)
    (runBody : ∀ (b : Bool) {μ0 : Matching (QBFV Φ k)}, IsAcceptable (qbfGraph Φ hk) μ0 →
      ModQuiet (fun w => lift (.inr (.inl w))) μ0 →
      BitsAt Φ k (if b then Function.update a v true else a) μ0 →
      μ0.val (lift (.inl .di)) = lift (.inl .di) →
      μ0.val (lift (.inl .be)) = lift (.inl .mbt) →
      ∃ μ', KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ0 μ' ∧
        IsAcceptable (qbfGraph Φ hk) μ' ∧
        ModQuiet (fun w => lift (.inr (.inl w))) μ' ∧
        BitsAt Φ k (if b then Function.update a v true else a) μ' ∧
        μ'.val (lift (.inl .di)) = lift (.inl .mbt) ∧
        μ'.val (lift (.inl .mbt)) = lift (.inl .di) ∧
        μ'.val (lift (.inl .be)) = lift (.inl .be) ∧
        ∀ x, x ≠ lift (.inl .di) → x ≠ lift (.inl .be) → x ≠ lift (.inl .mbt) →
          (∀ w, x ≠ lift (.inr (.inl w))) → (∀ bt : BitV Φ, x ≠ .inl (.bit bt)) →
          μ'.val x = μ0.val x) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet lift μ' ∧
      BitsAt Φ k a μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ u, x ≠ lift u) →
           (∀ bt : BitV Φ, x ≠ .inl (.bit bt)) → μ'.val x = μ.val x := by
  have hne : ∀ {u1 u2 : ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
    fun h e => h (hctx.inj e)
  -- Step 1: {caller, ent} (frees p 0)
  have hr1 : qbfRank Φ hk (lift (.inl .ent)) caller + k ≤
      qbfRank Φ hk (lift (.inl .ent)) (lift (.inl (.p 0))) := by
    have heq : qbfPref Φ k (lift (.inl .ent)) =
        [] ++ caller :: padBlock Φ k 0 ++ lift (.inl (.p 0)) :: padBlock Φ k 1 := by
      rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  have h_ent0 : μ.val (lift (.inl .ent)) = lift (.inl (.p 0)) := hquiet (.inl .ent)
  obtain ⟨μ1, st1, acc1, m1_cal, m1_ent, m1_p0, eq1⟩ :=
    step_transfer hk hacc h_cal h_ent0 (hne (by simp)) hcal_ent.1 hcal_ent.2 hr1
  have h1_body : ModQuiet (fun w => lift (.inr (.inl w))) μ1 := fun w => by
    rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inr (.inl w))
  have h1_port : ∀ i pv, μ1.val (lift (.inr (.inr (i, pv)))) = lift (.inr (.inr (i, portRest pv))) :=
    fun i pv => by
      rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inr (.inr (i, pv)))
  have h1_bits : BitsAt Φ k a μ1 := fun w idx => by
    rw [eq1 _ (hcb _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm]; exact hbits w idx
  -- Step 2: dispatch pass b = false (p 0 → p 1)
  obtain ⟨μ2, hr2, acc2, h2_body, h2_p0, h2_bits, m2_de, m2_di, m2_mbt, m2_be,
          m2_mb0, m2_o0, m2_p0m, m2_m0p, m2_p1, eq2⟩ :=
    forall_dispatch_run hk hctx false hav acc1 h1_body (h1_port 0) h1_bits
      (by rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inl .de))
      (by rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inl .mbt))
      (by rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inl .mb0))
      m1_p0
      (by rw [eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]; exact hquiet (.inl (.p 1)))
      (fun hA hQ hB hDi hBe => runBody false hA hQ hB hDi hBe)
  -- Step 3: flip f01 (p 1 → p 2, a v := true)
  obtain ⟨μ3, hr3, acc3, h3_p2, h3_bits, m3_p1m, m3_m1p, m3_p2, eq3⟩ :=
    forall_flip_run hk hctx false acc2
      (fun pv => by
        rw [eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
        exact h1_port 2 pv)
      h2_bits m2_p1
      (by
        rw [eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]
        exact hquiet (.inl (.p 2)))
  -- Step 4: dispatch pass b = true (p 2 → p 3)
  have h3_body : ModQuiet (fun w => lift (.inr (.inl w))) μ3 := fun w => by
    rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp))
            (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
    exact h2_body w
  have h3_p1q : ∀ pv, μ3.val (lift (.inr (.inr (1, pv)))) = lift (.inr (.inr (1, portRest pv))) :=
    fun pv => by
      rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp))
              (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
          eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
              (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
              (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
      exact h1_port 1 pv
  obtain ⟨μ4, hr4, acc4, h4_body, h4_p1, h4_bits, m4_de, m4_di, m4_mbt, m4_be,
          m4_mb1, m4_o1, m4_p2m, m4_m2p, m4_p3, eq4⟩ :=
    forall_dispatch_run hk hctx true (Function.update_self v true a) acc3 h3_body h3_p1q h3_bits
      (by rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]; exact m2_de)
      (by rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]; exact m2_mbt)
      (by
        rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]
        exact hquiet (.inl .mb1))
      m3_p2
      (by
        rw [eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]
        exact hquiet (.inl (.p 3)))
      (fun hA hQ hB hDi hBe => runBody true hA hQ hB hDi hBe)
  -- Step 5: flip f10 (p 3 → p 4, a v := false)
  obtain ⟨μ5, hr5, acc5, h5_p3, h5_bits_raw, m5_p3m, m5_m3p, m5_p4, eq5⟩ :=
    forall_flip_run hk hctx true acc4
      (fun pv => by
        rw [eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
        exact h1_port 3 pv)
      h4_bits m4_p3
      (by
        rw [eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq1 _ (hctx.ne_caller _) (hne (by simp)) (hne (by simp))]
        exact hquiet (.inl (.p 4)))
  have hupd_id : Function.update (Function.update a v true) v false = a := by
    funext w; by_cases h : w = v
    · subst h; simp [hav]
    · simp [Function.update, h]
  have h5_bits : BitsAt Φ k a μ5 := by simpa [hupd_id] using h5_bits_raw
  -- Step 6: outer unwind
  obtain ⟨μ6, hr6, acc6, m6_ent, m6_p0, m6_m0, m6_p1, m6_m1, m6_p2, m6_m2, m6_p3,
          m6_m3, m6_p4, m6_cal, m6_m, m6_ret, eq6⟩ :=
    forall_outer_unwind hk hctx hcm hrm hm_ne hret_steal hhand acc5
      (by
        rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq2 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
        exact m1_ent)
      (by
        rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m2_p0m)
      (by
        rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
        exact m3_p1m)
      (by
        rw [eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_p2m)
      m5_p3m m5_p4
      (by
        rw [eq5 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (fun _ => (hctx.ne_ret _).symm) (fun _ => hrb _),
            eq4 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm
                (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm
                (fun _ => (hctx.ne_ret _).symm) (fun _ => (hctx.ne_ret _).symm) hrb,
            eq3 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (fun _ => (hctx.ne_ret _).symm) (fun _ => hrb _),
            eq2 _ (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm
                (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm
                (fun _ => (hctx.ne_ret _).symm) (fun _ => (hctx.ne_ret _).symm) hrb,
            eq1 _ hctx.caller_ne_ret.symm (hctx.ne_ret _).symm (hctx.ne_ret _).symm]
        exact h_ret)
  refine ⟨μ6,
    Relation.ReflTransGen.head st1
      (Relation.ReflTransGen.trans hr2
        (Relation.ReflTransGen.trans hr3
          (Relation.ReflTransGen.trans hr4
            (Relation.ReflTransGen.trans hr5 hr6)))),
    acc6, ?_, ?_, m6_cal, m6_m, m6_ret, ?_⟩
  · intro u
    rcases u with f | (w | ⟨i, pv⟩)
    · cases f with
      | de =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_de
      | di =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_di
      | mbt =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_mbt
      | be =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_be
      | mb0 =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m2_mb0
      | o0 =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m2_o0
      | mb1 =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_mb1
      | o1 =>
        rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact m4_o1
      | ent => exact m6_ent
      | p j => fin_cases j <;> first | exact m6_p0 | exact m6_p1 | exact m6_p2 | exact m6_p3 | exact m6_p4
      | m j => fin_cases j <;> first | exact m6_m0 | exact m6_m1 | exact m6_m2 | exact m6_m3
    · rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
              (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
          eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
      exact h4_body w
    · fin_cases i
      · rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _),
            eq3 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact h2_p0 pv
      · rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _)]
        exact h4_p1 pv
      · rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)),
            eq5 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (fun _ => hctx.ne_bit _ _),
            eq4 _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (fun _ => hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
        exact h3_p2 pv
      · rw [eq6 _ (hctx.ne_caller _) (hctx.ne_ret _) (hm_ne _) (hne (by simp)) (hne (by simp)) (hne (by simp))
                (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp)) (hne (by simp))]
        exact h5_p3 pv
  · intro w idx
    rw [eq6 _ (hcb _).symm (hrb _).symm (hmb _).symm
            (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm
            (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm
            (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm (hctx.ne_bit _ _).symm
            (hctx.ne_bit _ _).symm]
    exact h5_bits w idx
  · intro x hxc hxr hxm hxl hxb
    rw [eq6 x hxc hxr hxm (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _),
        eq5 x (hxl _) (hxl _) (hxl _) (fun _ => hxl _) (fun idx => hxb ⟨v, idx⟩),
        eq4 x (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (fun _ => hxl _) (fun _ => hxl _) hxb,
        eq3 x (hxl _) (hxl _) (hxl _) (fun _ => hxl _) (fun idx => hxb ⟨v, idx⟩),
        eq2 x (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (hxl _) (fun _ => hxl _) (fun _ => hxl _) hxb,
        eq1 x hxc (hxl _) (hxl _)]

/-- Rank preconditions for calling module `M` from `(caller, ret, m_cal)`. -/
structure CallRanks (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    (caller ret m_cal : QBFV Φ k) (lift : ModV M → QBFV Φ k) : Prop where
  cal_ent : lift (ModV.ent M) ∈ qbfPref Φ k caller ∧
    qbfRank Φ hk caller (lift (ModV.ent M)) + k ≤ qbfRank Φ hk caller caller
  ret_steal : lift (ModV.out M) ∈ qbfPref Φ k ret ∧
    qbfRank Φ hk ret (lift (ModV.out M)) + k ≤ qbfRank Φ hk ret m_cal
  hand : caller ∈ qbfPref Φ k m_cal ∧
    qbfRank Φ hk m_cal caller + k ≤ qbfRank Φ hk m_cal m_cal ∧
    qbfRank Φ hk caller m_cal + k ≤ qbfRank Φ hk caller (lift (ModV.ent M))

theorem seq2_call_ranks {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.seq2 m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.seq2 m0 m1) caller ret lift) :
    CallRanks Φ hk m0 (lift (.inl .p0)) (lift (.inl .p1)) (lift (.inl .m0))
      (fun w => lift (.inr (.inl w))) ∧
    CallRanks Φ hk m1 (lift (.inl .p1)) (lift (.inl .p2)) (lift (.inl .m1))
      (fun w => lift (.inr (.inr w))) := by
  have hp0 : qbfPref Φ k (lift (.inl .p0)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m0)] ++ padBlock Φ k 1) ++
        lift (.inr (.inl (ModV.ent m0))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hp0' : qbfPref Φ k (lift (.inl .p0)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0) ++ lift (.inl .m0) :: padBlock Φ k 1 ++
        lift (.inr (.inl (ModV.ent m0))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hm0 : qbfPref Φ k (lift (.inl .m0)) =
      [lift (.inl .p1)] ++ lift (.inl .p0) :: padBlock Φ k 0 := by
    rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]
  have hp1a : qbfPref Φ k (lift (.inl .p1)) =
      [] ++ lift (.inr (.inl (ModV.out m0))) :: padBlock Φ k 0 ++
        lift (.inl .m0) :: (padBlock Φ k 1 ++ [lift (.inl .m1)] ++ padBlock Φ k 2 ++
          [lift (.inr (.inr (ModV.ent m1)))] ++ padBlock Φ k 3) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hp1b : qbfPref Φ k (lift (.inl .p1)) =
      ([lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0 ++ [lift (.inl .m0)] ++ padBlock Φ k 1 ++
        [lift (.inl .m1)] ++ padBlock Φ k 2) ++
        lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 3 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hp1c : qbfPref Φ k (lift (.inl .p1)) =
      ([lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0 ++ [lift (.inl .m0)] ++ padBlock Φ k 1) ++
        lift (.inl .m1) :: padBlock Φ k 2 ++
        lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 3 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hm1 : qbfPref Φ k (lift (.inl .m1)) =
      [lift (.inl .p2)] ++ lift (.inl .p1) :: padBlock Φ k 0 := by
    rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]
  have hp2 : qbfPref Φ k (lift (.inl .p2)) =
      [] ++ lift (.inr (.inr (ModV.out m1))) :: padBlock Φ k 0 ++
        lift (.inl .m1) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨⟨⟨by rw [hp0]; simp, qbfRank_gap_self hk hp0 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hp1a]; simp, qbfRank_gap_pair hk hp1a (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hm0]; simp, qbfRank_gap_self hk hm0 (by simp [padBlock_length]; omega),
            qbfRank_gap_pair hk hp0' (by simp [padBlock_length]; omega)⟩⟩,
          ⟨⟨by rw [hp1b]; simp, qbfRank_gap_self hk hp1b (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hp2]; simp, qbfRank_gap_pair hk hp2 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hm1]; simp, qbfRank_gap_self hk hm1 (by simp [padBlock_length]; omega),
            qbfRank_gap_pair hk hp1c (by simp [padBlock_length]; omega)⟩⟩⟩

theorem choice_call_ranks {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.choice m0 m1) → QBFV Φ k}
    (hctx : ModCtx Φ k (.choice m0 m1) caller ret lift) :
    CallRanks Φ hk m0 (lift (.inl .inp)) (lift (.inl .out)) (lift (.inl .m))
      (fun w => lift (.inr (.inl w))) ∧
    CallRanks Φ hk m1 (lift (.inl .inp)) (lift (.inl .out)) (lift (.inl .m))
      (fun w => lift (.inr (.inr w))) := by
  have hi0 : qbfPref Φ k (lift (.inl .inp)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m)] ++ padBlock Φ k 1) ++
        lift (.inr (.inl (ModV.ent m0))) :: (lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 2) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hi0' : qbfPref Φ k (lift (.inl .inp)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0) ++ lift (.inl .m) :: padBlock Φ k 1 ++
        lift (.inr (.inl (ModV.ent m0))) :: (lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 2) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hi1 : qbfPref Φ k (lift (.inl .inp)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m)] ++ padBlock Φ k 1 ++
        [lift (.inr (.inl (ModV.ent m0)))]) ++
        lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hi1' : qbfPref Φ k (lift (.inl .inp)) =
      ([lift (.inl .ent)] ++ padBlock Φ k 0) ++
        lift (.inl .m) :: (padBlock Φ k 1 ++ [lift (.inr (.inl (ModV.ent m0)))]) ++
        lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hm : qbfPref Φ k (lift (.inl .m)) =
      [lift (.inl .out)] ++ lift (.inl .inp) :: padBlock Φ k 0 := by
    rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]
  have ho0 : qbfPref Φ k (lift (.inl .out)) =
      [] ++ lift (.inr (.inl (ModV.out m0))) :: (lift (.inr (.inr (ModV.out m1))) :: padBlock Φ k 0) ++
        lift (.inl .m) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have ho1 : qbfPref Φ k (lift (.inl .out)) =
      [lift (.inr (.inl (ModV.out m0)))] ++ lift (.inr (.inr (ModV.out m1))) :: padBlock Φ k 0 ++
        lift (.inl .m) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨⟨⟨by rw [hi0]; simp, qbfRank_gap_self hk hi0 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [ho0]; simp, qbfRank_gap_pair hk ho0 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
            qbfRank_gap_pair hk hi0' (by simp [padBlock_length]; omega)⟩⟩,
          ⟨⟨by rw [hi1]; simp, qbfRank_gap_self hk hi1 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [ho1]; simp, qbfRank_gap_pair hk ho1 (by simp [padBlock_length]; omega)⟩,
           ⟨by rw [hm]; simp, qbfRank_gap_self hk hm (by simp [padBlock_length]; omega),
            qbfRank_gap_pair hk hi1' (by simp [padBlock_length]; omega)⟩⟩⟩

theorem forall_body_call_ranks {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift) :
    CallRanks Φ hk body (lift (.inl .di)) (lift (.inl .be)) (lift (.inl .mbt))
      (fun w => lift (.inr (.inl w))) := by
  have hdi : qbfPref Φ k (lift (.inl .di)) =
      ([lift (.inl .de)] ++ padBlock Φ k 0 ++ [lift (.inl .mbt)] ++ padBlock Φ k 1) ++
        lift (.inr (.inl (ModV.ent body))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hdi' : qbfPref Φ k (lift (.inl .di)) =
      ([lift (.inl .de)] ++ padBlock Φ k 0) ++ lift (.inl .mbt) :: padBlock Φ k 1 ++
        lift (.inr (.inl (ModV.ent body))) :: padBlock Φ k 2 := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  have hmbt : qbfPref Φ k (lift (.inl .mbt)) =
      [lift (.inl .be)] ++ lift (.inl .di) :: padBlock Φ k 0 := by
    rw [hctx.pref]; simp only [modPref, List.cons_append, List.nil_append]
  have hbe : qbfPref Φ k (lift (.inl .be)) =
      [] ++ lift (.inr (.inl (ModV.out body))) :: padBlock Φ k 0 ++
        lift (.inl .mbt) :: (padBlock Φ k 1 ++ [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2 ++
          [lift (.inr (.inr (0, .ent))), lift (.inr (.inr (1, .ent)))] ++ padBlock Φ k 3) := by
    rw [hctx.pref]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨⟨by rw [hdi]; simp, qbfRank_gap_self hk hdi (by simp [padBlock_length]; omega)⟩,
         ⟨by rw [hbe]; simp, qbfRank_gap_pair hk hbe (by simp [padBlock_length]; omega)⟩,
         ⟨by rw [hmbt]; simp, qbfRank_gap_self hk hmbt (by simp [padBlock_length]; omega),
          qbfRank_gap_pair hk hdi' (by simp [padBlock_length]; omega)⟩⟩

theorem root_call_ranks (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    CallRanks Φ hk (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr)) (.inl (.root .mr))
      (fun w => .inl (.mod w)) := by
  have hsrc : qbfPref Φ k (.inl (.root .src)) =
      ([.inl (.root .mr)] ++ padBlock Φ k 0) ++
        .inl (.mod (ModV.ent (compileProg Φ))) :: padBlock Φ k 1 := by
    simp only [qbfPref, corePref, rootPref, List.append_assoc, List.cons_append, List.nil_append]
  have hsrc' : qbfPref Φ k (.inl (.root .src)) =
      [] ++ .inl (.root .mr) :: padBlock Φ k 0 ++
        .inl (.mod (ModV.ent (compileProg Φ))) :: padBlock Φ k 1 := by
    simp only [qbfPref, corePref, rootPref, List.append_assoc, List.cons_append, List.nil_append]
  have hmr : qbfPref Φ k (.inl (.root .mr)) =
      [.inl (.root .rr)] ++ .inl (.root .src) :: padBlock Φ k 0 := by
    simp only [qbfPref, corePref, rootPref, List.cons_append, List.nil_append]
  have hrr : qbfPref Φ k (.inl (.root .rr)) =
      [] ++ .inl (.mod (ModV.out (compileProg Φ))) :: padBlock Φ k 0 ++
        .inl (.root .mr) :: (padBlock Φ k 1 ++ [.inl (.root .fin)] ++ padBlock Φ k 2) := by
    simp only [qbfPref, corePref, rootPref, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨⟨by rw [hsrc]; simp, qbfRank_gap_self hk hsrc (by simp [padBlock_length]; omega)⟩,
         ⟨by rw [hrr]; simp, qbfRank_gap_pair hk hrr (by simp [padBlock_length]; omega)⟩,
         ⟨by rw [hmr]; simp, qbfRank_gap_self hk hmr (by simp [padBlock_length]; omega),
          qbfRank_gap_pair hk hsrc' (by simp [padBlock_length]; omega)⟩⟩

/-- Structural recursion over `M : Prog Φ.qprefix.length`: if `ModSucceeds M a a'`, then
calling quiet `M` with `BitsAt a` reaches quiet `M` with `BitsAt a'`, `(caller, m_cal)`,
`ret` single, and all external vertices unchanged. -/
theorem mod_exec_and_unwind {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) :
    ∀ {caller ret m_cal : QBFV Φ k} {lift : ModV M → QBFV Φ k}
      (_hctx : ModCtx Φ k M caller ret lift)
      (_hcm : caller ≠ m_cal) (_hrm : ret ≠ m_cal) (_hm_ne : ∀ u, lift u ≠ m_cal)
      (_hcb : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
      (_hrb : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
      (_hmb : ∀ b : BitV Φ, m_cal ≠ .inl (.bit b))
      (_hranks : CallRanks Φ hk M caller ret m_cal lift)
      {a a' : Fin Φ.qprefix.length → Bool} (_hsem : ModSucceeds M a a')
      {μ : Matching (QBFV Φ k)} (_hacc : IsAcceptable (qbfGraph Φ hk) μ)
      (_hquiet : ModQuiet lift μ) (_hbits : BitsAt Φ k a μ)
      (_h_cal : μ.val caller = caller) (_h_ret : μ.val ret = m_cal),
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ' ∧
      IsAcceptable (qbfGraph Φ hk) μ' ∧
      ModQuiet lift μ' ∧
      BitsAt Φ k a' μ' ∧
      μ'.val caller = m_cal ∧ μ'.val m_cal = caller ∧ μ'.val ret = ret ∧
      ∀ x, x ≠ caller → x ≠ ret → x ≠ m_cal → (∀ u, x ≠ lift u) →
           (∀ bt : BitV Φ, x ≠ .inl (.bit bt)) → μ'.val x = μ.val x := by
  induction M with
  | noop =>
    intro caller ret m_cal lift hctx hcm hrm hm_ne hcb hrb hmb hranks a a' hsem μ hacc hquiet hbits h_cal h_ret
    subst hsem
    obtain ⟨μ', hr, acc', hq', mc, mm, mr, eq⟩ :=
      noop_exec_and_unwind hk hctx hcm hrm hm_ne hranks.cal_ent hranks.ret_steal hranks.hand
        hacc hquiet h_cal h_ret
    refine ⟨μ', hr, acc', hq', ?_, mc, mm, mr, fun x hxc hxr hxm hxl _ => eq x hxc hxr hxm hxl⟩
    intro v idx
    rw [eq _ (hcb _).symm (hrb _).symm (hmb _).symm (fun u => (hctx.ne_bit u _).symm)]
    exact hbits v idx
  | fail =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsem; cases hsem
  | port v kind s =>
    intro caller ret m_cal lift hctx hcm hrm hm_ne hcb hrb hmb hranks a a' hsem μ hacc hquiet hbits h_cal h_ret
    obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v kind s id (by simp [findPort])
    obtain ⟨μ', hr, acc', hq', hb', mc, mm, mr, eq⟩ :=
      port_exec_and_unwind hk hctx.inj hctx.pref hctx.ne_caller hctx.ne_ret hm_ne hctx.ne_bit
        hctx.caller_ne_ret hcm hrm hcb hrb hmb hfg hgeq hranks.cal_ent hranks.ret_steal hranks.hand
        hsem hacc hquiet hbits h_cal h_ret
    exact ⟨μ', hr, acc', hq', hb', mc, mm, mr,
      fun x hxc hxr hxm hxl hxb => eq x hxc hxr hxm hxl (fun idx => hxb ⟨v, idx⟩)⟩
  | seq2 m0 m1 ih0 ih1 =>
    intro caller ret m_cal lift hctx hcm hrm hm_ne hcb hrb hmb hranks a a' hsem μ hacc hquiet hbits h_cal h_ret
    rcases hsem with ⟨a1, hs0, hs1⟩
    obtain ⟨hr0, hr1⟩ := seq2_call_ranks hk hctx
    have hne : ∀ {u1 u2 : SeqV ⊕ ModV m0 ⊕ ModV m1}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
      fun h e => h (hctx.inj e)
    exact seq2_exec_and_unwind hk hctx hcm hrm hm_ne hcb hrb hmb
      hranks.cal_ent hranks.ret_steal hranks.hand hacc hquiet hbits h_cal h_ret
      (fun hA hQ hB hp0 hp1 =>
        ih0 (modCtx_seq0 hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
          (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hr0 hs0 hA hQ hB hp0 hp1)
      (fun hA hQ hB hp1 hp2 =>
        ih1 (modCtx_seq1 hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
          (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hr1 hs1 hA hQ hB hp1 hp2)
  | choice m0 m1 ih0 ih1 =>
    intro caller ret m_cal lift hctx hcm hrm hm_ne hcb hrb hmb hranks a a' hsem μ hacc hquiet hbits h_cal h_ret
    obtain ⟨hr0, hr1⟩ := choice_call_ranks hk hctx
    have hne : ∀ {u1 u2 : ChoiceV ⊕ ModV m0 ⊕ ModV m1}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
      fun h e => h (hctx.inj e)
    refine choice_exec_and_unwind hk hctx hcm hrm hm_ne hcb hrb hmb
      hranks.cal_ent hranks.ret_steal hranks.hand hacc hquiet hbits h_cal h_ret ?_
    intro μ1 hA hQ0 hQ1 hB hin hout
    rcases hsem with hs0 | hs1
    · obtain ⟨μ', hr, acc', hq0', hb', mi, mm, mo, eq⟩ :=
        ih0 (modCtx_choice0 hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
          (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hr0 hs0 hA hQ0 hB hin hout
      refine ⟨μ', hr, acc', hq0', fun w => ?_, hb', mi, mm, mo,
        fun x hxi hxo hxm hl0 _ hxb => eq x hxi hxo hxm hl0 hxb⟩
      rw [eq _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
      exact hQ1 w
    · obtain ⟨μ', hr, acc', hq1', hb', mi, mm, mo, eq⟩ :=
        ih1 (modCtx_choice1 hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
          (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hr1 hs1 hA hQ1 hB hin hout
      refine ⟨μ', hr, acc', fun w => ?_, hq1', hb', mi, mm, mo,
        fun x hxi hxo hxm _ hl1 hxb => eq x hxi hxo hxm hl1 hxb⟩
      rw [eq _ (hne (by simp)) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp)) (hctx.ne_bit _)]
      exact hQ0 w
  | forallVar v s0 s1 body ih =>
    intro caller ret m_cal lift hctx hcm hrm hm_ne hcb hrb hmb hranks a a' hsem μ hacc hquiet hbits h_cal h_ret
    rcases hsem with ⟨hav, rfl, hs0, hs1⟩
    have hrbd := forall_body_call_ranks hk hctx
    have hne : ∀ {u1 u2 : ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)}, u1 ≠ u2 → lift u1 ≠ lift u2 :=
      fun h e => h (hctx.inj e)
    refine forall_exec_and_unwind hk hctx hcm hrm hm_ne hcb hrb hmb
      hranks.cal_ent hranks.ret_steal hranks.hand hav hacc hquiet hbits h_cal h_ret ?_
    intro b μ0 hA hQ hB hdi hbe
    cases b
    · exact ih (modCtx_forall_body hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
        (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hrbd hs0 hA hQ hB hdi hbe
    · exact ih (modCtx_forall_body hctx) (hne (by simp)) (hne (by simp)) (fun _ => hne (by simp))
        (hctx.ne_bit _) (hctx.ne_bit _) (hctx.ne_bit _) hrbd hs1 hA hQ hB hdi hbe

theorem compileClause_succeeds (Φ : QBF) (a : Fin Φ.qprefix.length → Bool)
    (c j : ℕ) (cl : List (Fin Φ.qprefix.length × Bool))
    (h : evalClause a cl = true) :
    ModSucceeds (compileClause Φ c j cl) a a := by
  induction cl generalizing j with
  | nil => simp [evalClause] at h
  | cons lit rest ih =>
    rcases lit with ⟨v, pol⟩
    cases rest with
    | nil =>
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at h
      cases pol <;> simp [compileClause, ModSucceeds, h]
    | cons lit2 rest2 =>
      rw [evalClause, List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
      simp only [compileClause, ModSucceeds]
      rcases h with hv | hr
      · left; cases pol <;> simp [ModSucceeds, hv]
      · right; exact ih (j + 1) hr

theorem compileClauses_succeeds (Φ : QBF) (a : Fin Φ.qprefix.length → Bool)
    (c : ℕ) (cls : List (List (Fin Φ.qprefix.length × Bool)))
    (h : evalMatrix a cls = true) :
    ModSucceeds (compileClauses Φ c cls) a a := by
  induction cls generalizing c with
  | nil => rfl
  | cons cl rest ih =>
    cases rest with
    | nil =>
      simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true] at h
      exact compileClause_succeeds Φ a c 0 cl h
    | cons cl2 rest2 =>
      rw [evalMatrix, List.all_cons, Bool.and_eq_true] at h
      exact ⟨a, compileClause_succeeds Φ a c 0 cl h.1, ih (c + 1) h.2⟩

theorem compileSuffix_succeeds (Φ : QBF) :
    ∀ (rem : ℕ) (hr : rem ≤ Φ.qprefix.length) (qs : List Quant)
      (_hqs : qs = Φ.qprefix.drop (Φ.qprefix.length - rem))
      (a : Fin Φ.qprefix.length → Bool)
      (_ha : ∀ i : Fin Φ.qprefix.length, Φ.qprefix.length - rem ≤ i.val → a i = false)
      (_heval : evalPrefix qs (fun b =>
        evalMatrix (fun i =>
          if h : i.val < Φ.qprefix.length - rem then a i
          else b ⟨i.val - (Φ.qprefix.length - rem), by
            have hlen : qs.length = rem := by rw [_hqs, List.length_drop]; omega
            omega⟩) Φ.clauses) = true),
      ModSucceeds (compileSuffix Φ rem hr) a a := by
  intro rem
  induction rem with
  | zero =>
    intro hr qs hqs a _ heval
    have hqnil : qs = [] := by simp [hqs]
    subst hqnil
    simp only [evalPrefix, Nat.sub_zero] at heval
    have hmat : evalMatrix a Φ.clauses = true := by
      convert heval using 2
      funext i; simp [i.isLt]
    exact compileClauses_succeeds Φ a 0 Φ.clauses hmat
  | succ r ih =>
    intro hr qs hqs a ha heval
    let pos := Φ.qprefix.length - (r + 1)
    have hpos_lt : pos < Φ.qprefix.length := by omega
    let v : Fin Φ.qprefix.length := ⟨pos, hpos_lt⟩
    have hav : a v = false := ha v (le_refl _)
    have hdrop : Φ.qprefix.drop pos = Φ.qprefix[pos] :: Φ.qprefix.drop (Φ.qprefix.length - r) := by
      have h1 : Φ.qprefix.length - r = pos + 1 := by omega
      rw [h1, ← List.cons_getElem_drop_succ (h := hpos_lt)]
    have hqcons : qs = Φ.qprefix[pos] :: Φ.qprefix.drop (Φ.qprefix.length - r) := hqs.trans hdrop
    set qs' := Φ.qprefix.drop (Φ.qprefix.length - r)
    have hstep : ∀ (val : Bool),
        evalPrefix qs' (fun b =>
          evalMatrix (fun i =>
            if h : i.val < pos then a i
            else Fin.cases val b ⟨i.val - pos, by
              have hlen : qs'.length = r := by simp [qs', List.length_drop]; omega
              omega⟩) Φ.clauses) = true →
        ModSucceeds (compileSuffix Φ r (by omega)) (Function.update a v val) (Function.update a v val) := by
      intro val hv
      apply ih (by omega) qs' rfl (Function.update a v val)
      · intro i hi
        have hiv : i ≠ v := fun h => by subst h; simp [v, pos] at hi; omega
        simp [Function.update, hiv, ha i (by omega)]
      · convert hv using 2
        funext b; congr 1; funext i
        by_cases h1 : i.val < pos
        · have h2 : i.val < Φ.qprefix.length - r := by omega
          have hiv : i ≠ v := fun h => by subst h; simp [v, pos] at h1
          simp [h1, h2, Function.update, hiv]
        · by_cases h2 : i.val = pos
          · have hlt : i.val < Φ.qprefix.length - r := by omega
            have hiv : i = v := Fin.ext h2
            have hz : (⟨i.val - pos, by
                have hlen : qs'.length = r := by simp [qs', List.length_drop]; omega
                omega⟩ : Fin (qs'.length + 1)) = 0 := Fin.ext (by simp [h2])
            rw [dif_pos hlt, dif_neg h1, hz, Fin.cases_zero]
            subst hiv; simp
          · have h3 : ¬ (i.val < Φ.qprefix.length - r) := by omega
            have hs : (⟨i.val - pos, by
                have hlen : qs'.length = r := by simp [qs', List.length_drop]; omega
                omega⟩ : Fin (qs'.length + 1)) =
                Fin.succ ⟨i.val - (Φ.qprefix.length - r), by
                  have hlen : qs'.length = r := by simp [qs', List.length_drop]; omega
                  omega⟩ := Fin.ext (by simp; omega)
            simp only [h1, h3, ↓reduceDIte, hs, Fin.cases_succ]
    have hupd_f : Function.update a v false = a := by
      funext w; by_cases h : w = v
      · subst h; simp [hav]
      · simp [Function.update, h]
    have hupd_tf : Function.update (Function.update a v true) v false = a := by
      funext w; by_cases h : w = v
      · subst h; simp [hav]
      · simp [Function.update, h]
    simp only [compileSuffix]
    change ModSucceeds (match Φ.qprefix[pos] with
      | .all => .forallVar v 0 1 (compileSuffix Φ r (by omega))
      | .ex => .seq2 (.choice .noop (.port v .f01 0))
                     (.seq2 (compileSuffix Φ r (by omega)) (.port v .f10 0))) a a
    generalize hqdef : Φ.qprefix[pos] = q
    rw [hqdef] at hqcons
    subst hqcons
    cases q with
    | all =>
      simp only [evalPrefix, Bool.and_eq_true] at heval
      refine ⟨hav, rfl, ?_, hstep true heval.2⟩
      simpa [hupd_f] using hstep false heval.1
    | ex =>
      simp only [evalPrefix, Bool.or_eq_true] at heval
      rcases heval with hf | ht
      · refine ⟨a, Or.inl rfl, a, ?_, hupd_f.symm⟩
        simpa [hupd_f] using hstep false hf
      · refine ⟨Function.update a v true, Or.inr rfl, Function.update a v true,
                hstep true ht, hupd_tf.symm⟩

theorem compileProg_succeeds_of_eval (Φ : QBF) (h : Φ.eval = true) :
    ModSucceeds (compileProg Φ) (fun _ => false) (fun _ => false) := by
  apply compileSuffix_succeeds Φ Φ.qprefix.length le_rfl Φ.qprefix (by simp)
    (fun _ => false) (fun _ _ => rfl)
  simpa [QBF.eval] using h

/-- Root execution from `qbfStart` to the final matching `μ_fin` when `Φ.eval = true`. -/
theorem root_reach_fin (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (h : Φ.eval = true) :
    ∃ μ' : Matching (QBFV Φ k),
      KReachable (qbfGraph Φ hk) (qbfRank Φ hk) k (qbfStart Φ k) μ' ∧
      μ'.val (.inl (.root .src)) = .inl (.root .mr) ∧
      μ'.val (.inl (.root .mr)) = .inl (.root .src) ∧
      μ'.val (.inl (.root .rr)) = .inl (.root .fin) ∧
      μ'.val (.inl (.root .fin)) = .inl (.root .rr) ∧
      μ'.val (.inl (.root .fin0)) = .inl (.root .fin0) ∧
      ModQuiet (fun w => .inl (.mod w)) μ' ∧
      BitsAt Φ k (fun _ => false) μ' ∧
      ∀ p : PadV k, μ'.val (.inr p) = .inr (padMate p) := by
  obtain ⟨μ1, hr1, acc1, hq1, hb1, m1_src, m1_mr, m1_rr, eq1⟩ :=
    mod_exec_and_unwind hk (compileProg Φ) (modCtx_top Φ k)
      (by simp) (by simp) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (root_call_ranks Φ hk) (compileProg_succeeds_of_eval Φ h)
      (qbfStart_isAcceptable Φ hk) (fun _ => rfl) (fun _ _ => rfl) rfl rfl
  have h1_fin : μ1.val (.inl (.root .fin)) = .inl (.root .fin0) := by
    rw [eq1 _ (by simp) (by simp) (by simp) (fun _ h => by cases h) (fun _ h => by cases h)]
    rfl
  have hrr_fin : .inl (.root .fin) ∈ qbfPref Φ k (.inl (.root .rr)) ∧
      qbfRank Φ hk (.inl (.root .rr)) (.inl (.root .fin)) + k ≤
        qbfRank Φ hk (.inl (.root .rr)) (.inl (.root .rr)) := by
    have heq : qbfPref Φ k (.inl (.root .rr)) =
        ([.inl (.mod (ModV.out (compileProg Φ)))] ++ padBlock Φ k 0 ++
          [.inl (.root .mr)] ++ padBlock Φ k 1) ++ .inl (.root .fin) :: padBlock Φ k 2 := by
      simp only [qbfPref, corePref, rootPref, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨by rw [heq]; simp, qbfRank_gap_self hk heq (by simp [padBlock_length]; omega)⟩
  have hfin_rr : qbfRank Φ hk (.inl (.root .fin)) (.inl (.root .rr)) + k ≤
      qbfRank Φ hk (.inl (.root .fin)) (.inl (.root .fin0)) := by
    have heq : qbfPref Φ k (.inl (.root .fin)) =
        [] ++ .inl (.root .rr) :: padBlock Φ k 0 ++ .inl (.root .fin0) :: padBlock Φ k 1 := by
      simp only [qbfPref, corePref, rootPref, List.append_assoc, List.cons_append, List.nil_append]
    exact qbfRank_gap_pair hk heq (by simp [padBlock_length]; omega)
  obtain ⟨μ2, st2, _, m2_rr, m2_fin, m2_fin0, eq2⟩ :=
    step_transfer hk acc1 m1_rr h1_fin (by simp) hrr_fin.1 hrr_fin.2 hfin_rr
  refine ⟨μ2, Relation.ReflTransGen.tail hr1 st2, ?_, ?_, m2_rr, m2_fin, m2_fin0, ?_, ?_, ?_⟩
  · rw [eq2 _ (by simp) (by simp) (by simp)]; exact m1_src
  · rw [eq2 _ (by simp) (by simp) (by simp)]; exact m1_mr
  · intro u
    rw [eq2 _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
    exact hq1 u
  · intro v idx
    rw [eq2 _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
    exact hb1 v idx
  · intro p
    rw [eq2 _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h),
        eq1 _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ h => by cases h) (fun _ h => by cases h)]
    rfl

/-- Agent `u` wants to improve by at least `k` to neighbor `v` under matching `μ`. -/
def Wants (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (μ : Matching (QBFV Φ k)) (u v : QBFV Φ k) : Prop :=
  v ∈ qbfPref Φ k u ∧ qbfRank Φ hk u v + k ≤ qbfRank Φ hk u (μ.val u)

theorem qbfRank_ge_one (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {x y : QBFV Φ k}
    (hmem : y ∈ qbfPref Φ k x) : 1 ≤ qbfRank Φ hk x y := by
  obtain ⟨l1, l2, heq⟩ := List.append_of_mem hmem
  rw [qbfRank_pos hk heq]; omega

theorem not_wants_of_rank_one {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} {l : List (QBFV Φ k)} (heq : qbfPref Φ k u = μ.val u :: l) :
    ¬ Wants Φ hk μ u v := by
  rintro ⟨hmem, hgap⟩
  have hr1 : qbfRank Φ hk u (μ.val u) = 1 := by
    simpa using qbfRank_pos hk (show qbfPref Φ k u = [] ++ μ.val u :: l from heq)
  have hge := qbfRank_ge_one Φ hk hmem
  omega

theorem not_wants_of_rank_two {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v a : QBFV Φ k} {l : List (QBFV Φ k)} (heq : qbfPref Φ k u = a :: μ.val u :: l) :
    ¬ Wants Φ hk μ u v := by
  rintro ⟨hmem, hgap⟩
  have hr2 : qbfRank Φ hk u (μ.val u) = 2 := by
    simpa using qbfRank_pos hk (show qbfPref Φ k u = [a] ++ μ.val u :: l from heq)
  have hge := qbfRank_ge_one Φ hk hmem
  omega

theorem not_wants_pad {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p)) (p : PadV k) (u : QBFV Φ k) :
    ¬ Wants Φ hk μ (.inr p) u := by
  rintro ⟨hmem, hgap⟩
  rw [hpad p, qbfRank_pad_mate hk p] at hgap
  have hge := qbfRank_ge_one Φ hk hmem
  omega

theorem not_wants_of_mem_suffix {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} {l1 l2 : List (QBFV Φ k)} (heq : qbfPref Φ k u = l1 ++ μ.val u :: l2)
    (hmem : v ∈ l2) : ¬ Wants Φ hk μ u v := by
  rintro ⟨_, hgap⟩
  obtain ⟨s1, s2, hs⟩ := List.append_of_mem hmem
  subst hs
  exact qbfRank_not_gap_rev hk (by simpa [List.append_assoc] using heq) hgap

theorem wants_mem_prefix {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} {l1 l2 : List (QBFV Φ k)} (heq : qbfPref Φ k u = l1 ++ μ.val u :: l2)
    (hw : Wants Φ hk μ u v) : v ∈ l1 := by
  have hmem : v ∈ l1 ++ μ.val u :: l2 := heq ▸ hw.1
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with h1 | rfl | h2
  · exact h1
  · have := hw.2; omega
  · exact absurd hw (not_wants_of_mem_suffix hk heq h2)

theorem mem_padBlock_exists {Φ : QBF} {k : ℕ} {b : Fin 4} {v : QBFV Φ k}
    (h : v ∈ padBlock Φ k b) : ∃ p : PadV k, v = .inr p := by
  simp only [padBlock, List.mem_map] at h
  rcases h with ⟨j, _, rfl⟩; exact ⟨(b, j), rfl⟩

theorem mem_padBlock0m1_exists {Φ : QBF} {k : ℕ} {v : QBFV Φ k}
    (h : v ∈ padBlock0m1 Φ k) : ∃ p : PadV k, v = .inr p := by
  simp only [padBlock0m1, List.mem_map] at h
  rcases h with ⟨j, _, rfl⟩; exact ⟨(⟨0, by decide⟩, j), rfl⟩

theorem not_wants_of_pref_single {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
    {u v a : QBFV Φ k} {b : Fin 4} {l2 : List (QBFV Φ k)}
    (heq : qbfPref Φ k u = (a :: padBlock Φ k b) ++ μ.val u :: l2)
    (hw : Wants Φ hk μ u v) (hva : ¬ Wants Φ hk μ a u) : ¬ Wants Φ hk μ v u := by
  have hmem := wants_mem_prefix hk heq hw
  simp only [List.mem_cons] at hmem
  rcases hmem with rfl | hp
  · exact hva
  · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp
    exact not_wants_pad hk hpad p u

theorem not_wants_of_pref_two {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
    {u v a1 a2 : QBFV Φ k} {b : Fin 4} {l2 : List (QBFV Φ k)}
    (heq : qbfPref Φ k u = (a1 :: a2 :: padBlock Φ k b) ++ μ.val u :: l2)
    (hw : Wants Φ hk μ u v) (h1 : ¬ Wants Φ hk μ a1 u) (h2 : ¬ Wants Φ hk μ a2 u) :
    ¬ Wants Φ hk μ v u := by
  have hmem := wants_mem_prefix hk heq hw
  simp only [List.mem_cons] at hmem
  rcases hmem with rfl | rfl | hp
  · exact h1
  · exact h2
  · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp
    exact not_wants_pad hk hpad p u

/-- In `bitMatch0`, `portTu` never wants to switch to its attached port's `c_` vertex. -/
theorem bitMatch0_not_wants_port_c {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ}
    {g : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some g)
    {μ : Matching (QBFV Φ k)} (hbits : BitsAt Φ k (fun _ => false) μ) :
    ¬ Wants Φ hk μ (portTu Φ k v kind s) (.inl (.mod (g .c_))) := by
  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
  have hL : 6 ≤ bitLen Φ v := by omega
  cases kind with
  | r0 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v false s hf
    have htu_eq : (4 * s + 3) % bitLen Φ v = 4 * s + 3 := Nat.mod_eq_of_lt (by omega)
    have hmu : μ.val (portTu Φ k v .r0 s) = bitV Φ k v (4 * s + 4) (by omega) := by
      have hm := hbits v ⟨(4 * s + 3) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hbm : bitMatch0 Φ v ⟨(4 * s + 3) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
          ⟨4 * s + 4, by omega⟩ := by
        ext; simp only [bitMatch0, htu_eq]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      simpa [portTu, portTuNat, hbm, bitV] using hm
    have heq : qbfPref Φ k (portTu Φ k v .r0 s) =
        μ.val (portTu Φ k v .r0 s) ::
          (padBlock Φ k 0 ++ [bitV Φ k v (4 * s + 2) (by omega)] ++
            [.inl (.mod (g .c_))] ++ padBlock Φ k 1) := by
      rw [hmu]
      change bitPref Φ k ⟨v, ⟨(4 * s + 3) % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 3 - 3 = 4 * s := by omega
      have hdiv : (4 * s) / 4 = s := by omega
      have hmod : (4 * s) % 4 = 0 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, Bool.false_eq_true, ↓reduceIte,
        and_self, true_or, portVertList, hf, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    exact not_wants_of_rank_one hk heq
  | r1 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v true s hf
    have htu_eq : (4 * s + 4) % bitLen Φ v = 4 * s + 4 := Nat.mod_eq_of_lt (by omega)
    have hmu : μ.val (portTu Φ k v .r1 s) = bitV Φ k v (4 * s + 3) (by omega) := by
      have hm := hbits v ⟨(4 * s + 4) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hbm : bitMatch0 Φ v ⟨(4 * s + 4) % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
          ⟨4 * s + 3, by omega⟩ := by
        ext; simp only [bitMatch0, htu_eq]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; simp
      simpa [portTu, portTuNat, hbm, bitV] using hm
    have heq : qbfPref Φ k (portTu Φ k v .r1 s) =
        ([bitV Φ k v (4 * s + 5) (by omega)] ++ padBlock Φ k 0) ++
          μ.val (portTu Φ k v .r1 s) :: (.inl (.mod (g .c_)) :: padBlock Φ k 1) := by
      rw [hmu]
      change bitPref Φ k ⟨v, ⟨(4 * s + 4) % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 4 - 3 = 4 * s + 1 := by omega
      have hdiv : (4 * s + 1) / 4 = s := by omega
      have hmod : (4 * s + 1) % 4 = 1 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, ↓reduceIte,
        and_self, or_true, portVertList, hf, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    exact not_wants_of_mem_suffix hk heq (by simp)
  | f01 =>
    have hs0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) s hf
    subst hs0
    have htu_eq : 1 % bitLen Φ v = 1 := Nat.mod_eq_of_lt (by omega)
    have hmu : μ.val (portTu Φ k v .f01 0) = bitV Φ k v 2 (by omega) := by
      have hm := hbits v ⟨1 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hbm : bitMatch0 Φ v ⟨1 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ = ⟨2, by omega⟩ := by
        ext; simp only [bitMatch0, htu_eq]
        rw [dif_neg (by omega), dif_neg (by omega)]; simp
      simpa [portTu, portTuNat, hbm, bitV] using hm
    have heq : qbfPref Φ k (portTu Φ k v .f01 0) =
        μ.val (portTu Φ k v .f01 0) ::
          (padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 ++
            [.inl (.mod (g .c_))] ++ padBlock Φ k 2) := by
      rw [hmu]
      change bitPref Φ k ⟨v, ⟨1 % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_pos rfl]
      simp only [portVertList, hf, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_rank_one hk heq
  | f10 =>
    have hs0 := findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) s hf
    subst hs0
    have htu_eq : 0 % bitLen Φ v = 0 := Nat.mod_eq_of_lt (by omega)
    have hmu : μ.val (portTu Φ k v .f10 0) = bitV Φ k v (bitLen Φ v - 1) (by omega) := by
      have hm := hbits v ⟨0 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hbm : bitMatch0 Φ v ⟨0 % bitLen Φ v, Nat.mod_lt _ (by omega)⟩ =
          ⟨bitLen Φ v - 1, by omega⟩ := by
        ext; simp only [bitMatch0, htu_eq, ↓reduceDIte]
      simpa [portTu, portTuNat, hbm, bitV] using hm
    have heq : qbfPref Φ k (portTu Φ k v .f10 0) =
        (portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0) ++
          μ.val (portTu Φ k v .f10 0) ::
            (padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++
              [.inl (.mod (g .c_))] ++ padBlock Φ k 2) := by
      rw [hmu]
      change bitPref Φ k ⟨v, ⟨0 % bitLen Φ v, _⟩⟩ = _
      simp only [htu_eq]; unfold bitPref; dsimp only
      rw [dif_pos rfl]
      simp only [portVertList, hf, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_mem_suffix hk heq (by simp)

/-- No blocking pair touches a quiet 4-vertex cycle (`SinkV`) whose entry does not want `d`. -/
theorem sink_quiet_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    (hpref : ∀ t, qbfPref Φ k (lift t) = sinkPref Φ k entry lift t)
    {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
    (hquiet : ∀ t, μ.val (lift t) = lift (sinkRest t))
    (hentry : ¬ Wants Φ hk μ entry (lift .d)) :
    ∀ t x, Wants Φ hk μ (lift t) x → ¬ Wants Φ hk μ x (lift t) := by
  have ha : ∀ x, ¬ Wants Φ hk μ (lift .a) x := fun x =>
    not_wants_of_rank_one hk (by rw [hquiet .a, hpref .a]; rfl)
  intro t x hw
  cases t with
  | d =>
    have heq : qbfPref Φ k (lift .d) = (entry :: padBlock Φ k 0) ++ μ.val (lift .d) :: padBlock Φ k 1 := by
      rw [hquiet .d, hpref .d]; simp only [sinkPref, sinkRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw hentry
  | a => exact (ha x hw).elim
  | b =>
    have heq : qbfPref Φ k (lift .b) = (lift .a :: padBlock Φ k 0) ++ μ.val (lift .b) :: padBlock Φ k 1 := by
      rw [hquiet .b, hpref .b]; simp only [sinkPref, sinkRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw (ha _)
  | c => exact (not_wants_of_rank_one hk (by rw [hquiet .c, hpref .c]; rfl) hw).elim

/-- No blocking pair touches a quiet `Port` gadget when bits are at `0` and caller does not want `ent`. -/
theorem port_quiet_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ}
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k}
    (hpref : ∀ pv, qbfPref Φ k (lift pv) =
      portPref Φ k caller ret (portTv Φ k v kind s) (portTu Φ k v kind s) lift pv)
    {g : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some g)
    (hg_eq : ∀ pv, lift pv = .inl (.mod (g pv)))
    {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
    (hbits : BitsAt Φ k (fun _ => false) μ)
    (hquiet : ∀ pv, μ.val (lift pv) = lift (portRest pv))
    (hcal : ¬ Wants Φ hk μ caller (lift .ent)) :
    ∀ pv x, Wants Φ hk μ (lift pv) x → ¬ Wants Φ hk μ x (lift pv) := by
  have hinp : ∀ x, ¬ Wants Φ hk μ (lift .inp) x := fun x =>
    not_wants_of_rank_one hk (by rw [hquiet .inp, hpref .inp]; rfl)
  have hh : ∀ x, ¬ Wants Φ hk μ (lift .h) x := fun x =>
    not_wants_of_rank_one hk (by rw [hquiet .h, hpref .h]; rfl)
  have hq : ∀ x, ¬ Wants Φ hk μ (lift .q) x := fun x =>
    not_wants_of_rank_one hk (by rw [hquiet .q, hpref .q]; rfl)
  have hs : ∀ x, ¬ Wants Φ hk μ (lift .s) x := by
    rintro x ⟨hmem, hgap⟩
    have heq : qbfPref Φ k (lift .s) =
        ([lift .q] ++ padBlock0m1 Φ k) ++ lift .ent :: (lift .x :: padBlock Φ k 1) := by
      rw [hpref .s]; simp only [portPref, List.append_assoc, List.cons_append, List.nil_append]
    rw [hquiet .s] at hgap
    have hr : qbfRank Φ hk (lift .s) (lift .ent) = k := by
      rw [qbfRank_pos hk heq]; simp [padBlock0m1]; omega
    have hge := qbfRank_ge_one Φ hk hmem
    dsimp only [portRest] at hgap; omega
  intro pv x hw
  cases pv with
  | ent =>
    have heq : qbfPref Φ k (lift .ent) =
        (caller :: padBlock Φ k 0) ++ μ.val (lift .ent) :: (padBlock Φ k 1 ++ [lift .d] ++ padBlock Φ k 2) := by
      rw [hquiet .ent, hpref .ent]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw hcal
  | s => exact (hs x hw).elim
  | x =>
    have heq : qbfPref Φ k (lift .x) =
        (lift .s :: padBlock Φ k 0) ++ μ.val (lift .x) :: padBlock Φ k 1 := by
      rw [hquiet .x, hpref .x]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw (hs _)
  | inp => exact (hinp x hw).elim
  | h => exact (hh x hw).elim
  | c_ =>
    have heq : qbfPref Φ k (lift .c_) =
        (portTu Φ k v kind s :: padBlock Φ k 0) ++ μ.val (lift .c_) :: padBlock Φ k 1 := by
      rw [hquiet .c_, hpref .c_]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw (by rw [hg_eq .c_]; exact bitMatch0_not_wants_port_c hk hf hbits)
  | e =>
    have heq : qbfPref Φ k (lift .e) =
        (lift .h :: padBlock Φ k 0) ++ μ.val (lift .e) :: (lift .d :: padBlock Φ k 1) := by
      rw [hquiet .e, hpref .e]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
    exact not_wants_of_pref_single hk hpad heq hw (hh _)
  | q => exact (hq x hw).elim
  | d =>
    have heq : qbfPref Φ k (lift .d) =
        ([lift .ent] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1) ++
          μ.val (lift .d) :: padBlock Φ k 2 := by
      rw [hquiet .d, hpref .d]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
    have hmem := wants_mem_prefix hk heq hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · have he : qbfPref Φ k (lift .ent) =
          ([caller] ++ padBlock Φ k 0) ++ μ.val (lift .ent) :: (padBlock Φ k 1 ++ lift .d :: padBlock Φ k 2) := by
        rw [hquiet .ent, hpref .ent]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
      exact not_wants_of_mem_suffix hk he (by simp)
    · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp0; exact not_wants_pad hk hpad p _
    · have he : qbfPref Φ k (lift .e) =
          ([lift .h] ++ padBlock Φ k 0) ++ μ.val (lift .e) :: (lift .d :: padBlock Φ k 1) := by
        rw [hquiet .e, hpref .e]; simp only [portPref, portRest, List.append_assoc, List.cons_append, List.nil_append]
      exact not_wants_of_mem_suffix hk he (by simp)
    · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp1; exact not_wants_pad hk hpad p _
  | out => exact (not_wants_of_rank_one hk (by rw [hquiet .out, hpref .out]; rfl) hw).elim
  | tin t =>
    exact sink_quiet_stable hk (fun u => hpref (.tin u)) hpad (fun u => hquiet (.tin u)) (hinp _) t x hw
  | tq t =>
    exact sink_quiet_stable hk (fun u => hpref (.tq u)) hpad (fun u => hquiet (.tq u)) (hq _) t x hw

/-- In any quiet module `M`, `ModV.out M` never wants `ret`. -/
theorem mod_quiet_out_not_wants_ret {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    (hctx : ModCtx Φ k M caller ret lift)
    {μ : Matching (QBFV Φ k)} (hquiet : ModQuiet lift μ) :
    ¬ Wants Φ hk μ (lift (ModV.out M)) ret := by
  cases M with
  | noop =>
    exact not_wants_of_rank_one hk (by dsimp only [ModV.out]; rw [hquiet NoopV.out, hctx.pref]; rfl)
  | fail =>
    exact not_wants_of_rank_one hk (by dsimp only [ModV.out]; rw [hquiet FailV.out, hctx.pref]; rfl)
  | port v kind s =>
    exact not_wants_of_rank_one hk (by dsimp only [ModV.out]; rw [hquiet PortV.out, hctx.pref]; rfl)
  | seq2 m0 m1 =>
    have heq : qbfPref Φ k (lift (.inl .p2)) =
        ([lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++
          μ.val (lift (.inl .p2)) :: (padBlock Φ k 1 ++ ret :: padBlock Φ k 2) := by
      rw [hquiet (.inl .p2), hctx.pref]
      simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
    exact not_wants_of_mem_suffix hk heq (by simp)
  | choice m0 m1 =>
    have heq : qbfPref Φ k (lift (.inl .out)) =
        ([lift (.inr (.inl (ModV.out m0))), lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++
          μ.val (lift (.inl .out)) :: (padBlock Φ k 1 ++ ret :: padBlock Φ k 2) := by
      rw [hquiet (.inl .out), hctx.pref]
      simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
    exact not_wants_of_mem_suffix hk heq (by simp)
  | forallVar v s0 s1 body =>
    have heq : qbfPref Φ k (lift (.inl (.p 4))) =
        ([lift (.inr (.inr (3, .out)))] ++ padBlock Φ k 0) ++
          μ.val (lift (.inl (.p 4))) :: (padBlock Φ k 1 ++ ret :: padBlock Φ k 2) := by
      rw [hquiet (.inl (.p 4)), hctx.pref]
      simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
    exact not_wants_of_mem_suffix hk heq (by simp)

/-- No blocking pair touches any vertex of a quiet module `M` when pads are at `padMate`,
bits are at `0`, and `caller` does not want `ModV.ent M`. -/
theorem mod_quiet_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) :
    ∀ {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
      (_hctx : ModCtx Φ k M caller ret lift)
      {μ : Matching (QBFV Φ k)}
      (_hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
      (_hbits : BitsAt Φ k (fun _ => false) μ)
      (_hquiet : ModQuiet lift μ)
      (_hcal : ¬ Wants Φ hk μ caller (lift (ModV.ent M)))
      (u : ModV M) (x : QBFV Φ k),
      Wants Φ hk μ (lift u) x → ¬ Wants Φ hk μ x (lift u) := by
  induction M with
  | noop =>
    intro caller ret lift hctx μ hpad _ hquiet hcal u x hw
    cases u with
    | ent =>
      have heq : qbfPref Φ k (lift NoopV.ent) =
          (caller :: padBlock Φ k 0) ++ μ.val (lift NoopV.ent) :: padBlock Φ k 1 := by
        rw [hquiet NoopV.ent, hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
      exact not_wants_of_pref_single hk hpad heq hw hcal
    | out =>
      exact (not_wants_of_rank_one hk (by rw [hquiet NoopV.out, hctx.pref]; rfl) hw).elim
  | fail =>
    intro caller ret lift hctx μ hpad _ hquiet hcal u x hw
    have hinp : ∀ y, ¬ Wants Φ hk μ (lift FailV.inp) y := fun y =>
      not_wants_of_rank_one hk (by rw [hquiet FailV.inp, hctx.pref]; rfl)
    cases u with
    | ent =>
      have heq : qbfPref Φ k (lift FailV.ent) =
          (caller :: padBlock Φ k 0) ++ μ.val (lift FailV.ent) :: padBlock Φ k 1 := by
        rw [hquiet FailV.ent, hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
      exact not_wants_of_pref_single hk hpad heq hw hcal
    | inp => exact (hinp x hw).elim
    | om => exact (not_wants_of_rank_one hk (by rw [hquiet FailV.om, hctx.pref]; rfl) hw).elim
    | out => exact (not_wants_of_rank_one hk (by rw [hquiet FailV.out, hctx.pref]; rfl) hw).elim
    | sink t =>
      exact sink_quiet_stable hk (fun s => hctx.pref (FailV.sink s)) hpad
        (fun s => hquiet (FailV.sink s)) (hinp _) t x hw
  | port v kind s =>
    intro caller ret lift hctx μ hpad hbits hquiet hcal u x hw
    obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v kind s id (by simp [findPort])
    exact port_quiet_stable hk hctx.pref hfg hgeq hpad hbits hquiet hcal u x hw
  | seq2 m0 m1 ih0 ih1 =>
    intro caller ret lift hctx μ hpad hbits hquiet hcal u x hw
    have hp0 : ∀ y, ¬ Wants Φ hk μ (lift (.inl .p0)) y := fun y =>
      not_wants_of_rank_one hk (by rw [hquiet (.inl .p0), hctx.pref]; rfl)
    rcases u with s | (w | w)
    · cases s with
      | ent =>
        have heq : qbfPref Φ k (lift (.inl .ent)) =
            (caller :: padBlock Φ k 0) ++ μ.val (lift (.inl .ent)) :: padBlock Φ k 1 := by
          rw [hquiet (.inl .ent), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw hcal
      | p0 => exact (hp0 x hw).elim
      | m0 => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .m0), hctx.pref]; rfl) hw).elim
      | p1 =>
        have heq : qbfPref Φ k (lift (.inl .p1)) =
            (lift (.inr (.inl (ModV.out m0))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .p1)) :: (padBlock Φ k 1 ++ [lift (.inl .m1)] ++ padBlock Φ k 2 ++
                [lift (.inr (.inr (ModV.ent m1)))] ++ padBlock Φ k 3) := by
          rw [hquiet (.inl .p1), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw
          (mod_quiet_out_not_wants_ret hk m0 (modCtx_seq0 hctx) (fun z => hquiet (.inr (.inl z))))
      | m1 => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .m1), hctx.pref]; rfl) hw).elim
      | p2 =>
        have heq : qbfPref Φ k (lift (.inl .p2)) =
            (lift (.inr (.inr (ModV.out m1))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .p2)) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
          rw [hquiet (.inl .p2), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw
          (mod_quiet_out_not_wants_ret hk m1 (modCtx_seq1 hctx) (fun z => hquiet (.inr (.inr z))))
    · exact ih0 (modCtx_seq0 hctx) hpad hbits (fun z => hquiet (.inr (.inl z))) (hp0 _) w x hw
    · refine ih1 (modCtx_seq1 hctx) hpad hbits (fun z => hquiet (.inr (.inr z))) ?_ w x hw
      have heq : qbfPref Φ k (lift (.inl .p1)) =
          ([lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0) ++
            μ.val (lift (.inl .p1)) :: (padBlock Φ k 1 ++ [lift (.inl .m1)] ++ padBlock Φ k 2 ++
              lift (.inr (.inr (ModV.ent m1))) :: padBlock Φ k 3) := by
        rw [hquiet (.inl .p1), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
      exact not_wants_of_mem_suffix hk heq (by simp)
  | choice m0 m1 ih0 ih1 =>
    intro caller ret lift hctx μ hpad hbits hquiet hcal u x hw
    have hinp : ∀ y, ¬ Wants Φ hk μ (lift (.inl .inp)) y := fun y =>
      not_wants_of_rank_one hk (by rw [hquiet (.inl .inp), hctx.pref]; rfl)
    rcases u with c | (w | w)
    · cases c with
      | ent =>
        have heq : qbfPref Φ k (lift (.inl .ent)) =
            (caller :: padBlock Φ k 0) ++ μ.val (lift (.inl .ent)) :: padBlock Φ k 1 := by
          rw [hquiet (.inl .ent), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw hcal
      | inp => exact (hinp x hw).elim
      | m => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .m), hctx.pref]; rfl) hw).elim
      | out =>
        have heq : qbfPref Φ k (lift (.inl .out)) =
            (lift (.inr (.inl (ModV.out m0))) :: lift (.inr (.inr (ModV.out m1))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .out)) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
          rw [hquiet (.inl .out), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_two hk hpad heq hw
          (mod_quiet_out_not_wants_ret hk m0 (modCtx_choice0 hctx) (fun z => hquiet (.inr (.inl z))))
          (mod_quiet_out_not_wants_ret hk m1 (modCtx_choice1 hctx) (fun z => hquiet (.inr (.inr z))))
    · exact ih0 (modCtx_choice0 hctx) hpad hbits (fun z => hquiet (.inr (.inl z))) (hinp _) w x hw
    · exact ih1 (modCtx_choice1 hctx) hpad hbits (fun z => hquiet (.inr (.inr z))) (hinp _) w x hw
  | forallVar v s0 s1 body ih =>
    intro caller ret lift hctx μ hpad hbits hquiet hcal u x hw
    have hdi : ∀ y, ¬ Wants Φ hk μ (lift (.inl .di)) y := fun y =>
      not_wants_of_rank_one hk (by rw [hquiet (.inl .di), hctx.pref]; rfl)
    have hp0 : ∀ y, ¬ Wants Φ hk μ (lift (.inl (.p 0))) y := fun y =>
      not_wants_of_rank_one hk (by rw [hquiet (.inl (.p 0)), hctx.pref]; rfl)
    have hpout : ∀ i : Fin 4, ∀ y, ¬ Wants Φ hk μ (lift (.inr (.inr (i, .out)))) y := fun i y => by
      fin_cases i <;> exact not_wants_of_rank_one hk (by rw [hquiet (.inr (.inr (_, .out))), hctx.pref]; rfl)
    rcases u with f | (w | ⟨i, pv⟩)
    · cases f with
      | de =>
        have heq : qbfPref Φ k (lift (.inl .de)) =
            (lift (.inl (.p 0)) :: lift (.inl (.p 2)) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .de)) :: padBlock Φ k 1 := by
          rw [hquiet (.inl .de), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        refine not_wants_of_pref_two hk hpad heq hw (hp0 _) ?_
        have hp2 : qbfPref Φ k (lift (.inl (.p 2))) =
            ([lift (.inr (.inr (2, .out)))] ++ padBlock Φ k 0) ++
              μ.val (lift (.inl (.p 2))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 2 ++
                lift (.inl .de) :: padBlock Φ k 3) := by
          rw [hquiet (.inl (.p 2)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_mem_suffix hk hp2 (by simp)
      | di => exact (hdi x hw).elim
      | mbt => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .mbt), hctx.pref]; rfl) hw).elim
      | be =>
        have heq : qbfPref Φ k (lift (.inl .be)) =
            (lift (.inr (.inl (ModV.out body))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .be)) :: (padBlock Φ k 1 ++ [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2 ++
                [lift (.inr (.inr (0, .ent))), lift (.inr (.inr (1, .ent)))] ++ padBlock Φ k 3) := by
          rw [hquiet (.inl .be), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw
          (mod_quiet_out_not_wants_ret hk body (modCtx_forall_body hctx) (fun z => hquiet (.inr (.inl z))))
      | mb0 => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .mb0), hctx.pref]; rfl) hw).elim
      | o0 =>
        have heq : qbfPref Φ k (lift (.inl .o0)) =
            (lift (.inr (.inr (0, .out))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .o0)) :: (padBlock Φ k 1 ++ [lift (.inl (.p 1))] ++ padBlock Φ k 2) := by
          rw [hquiet (.inl .o0), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw (hpout 0 _)
      | mb1 => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl .mb1), hctx.pref]; rfl) hw).elim
      | o1 =>
        have heq : qbfPref Φ k (lift (.inl .o1)) =
            (lift (.inr (.inr (1, .out))) :: padBlock Φ k 0) ++
              μ.val (lift (.inl .o1)) :: (padBlock Φ k 1 ++ [lift (.inl (.p 3))] ++ padBlock Φ k 2) := by
          rw [hquiet (.inl .o1), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw (hpout 1 _)
      | ent =>
        have heq : qbfPref Φ k (lift (.inl .ent)) =
            (caller :: padBlock Φ k 0) ++ μ.val (lift (.inl .ent)) :: padBlock Φ k 1 := by
          rw [hquiet (.inl .ent), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_pref_single hk hpad heq hw hcal
      | m j => exact (not_wants_of_rank_one hk (by rw [hquiet (.inl (.m j)), hctx.pref]; rfl) hw).elim
      | p j =>
        fin_cases j
        · exact (hp0 x hw).elim
        · have heq : qbfPref Φ k (lift (.inl (.p 1))) =
              (lift (.inl .o0) :: padBlock Φ k 0) ++
                μ.val (lift (.inl (.p 1))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 1))] ++ padBlock Φ k 2 ++
                  [lift (.inr (.inr (2, .ent)))] ++ padBlock Φ k 3) := by
            rw [hquiet (.inl (.p 1)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          refine not_wants_of_pref_single hk hpad heq hw ?_
          have ho : qbfPref Φ k (lift (.inl .o0)) =
              ([lift (.inr (.inr (0, .out)))] ++ padBlock Φ k 0) ++
                μ.val (lift (.inl .o0)) :: (padBlock Φ k 1 ++ lift (.inl (.p 1)) :: padBlock Φ k 2) := by
            rw [hquiet (.inl .o0), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          exact not_wants_of_mem_suffix hk ho (by simp)
        · have heq : qbfPref Φ k (lift (.inl (.p 2))) =
              (lift (.inr (.inr (2, .out))) :: padBlock Φ k 0) ++
                μ.val (lift (.inl (.p 2))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 2))] ++ padBlock Φ k 2 ++
                  [lift (.inl .de)] ++ padBlock Φ k 3) := by
            rw [hquiet (.inl (.p 2)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          exact not_wants_of_pref_single hk hpad heq hw (hpout 2 _)
        · have heq : qbfPref Φ k (lift (.inl (.p 3))) =
              (lift (.inl .o1) :: padBlock Φ k 0) ++
                μ.val (lift (.inl (.p 3))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 3))] ++ padBlock Φ k 2 ++
                  [lift (.inr (.inr (3, .ent)))] ++ padBlock Φ k 3) := by
            rw [hquiet (.inl (.p 3)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          refine not_wants_of_pref_single hk hpad heq hw ?_
          have ho : qbfPref Φ k (lift (.inl .o1)) =
              ([lift (.inr (.inr (1, .out)))] ++ padBlock Φ k 0) ++
                μ.val (lift (.inl .o1)) :: (padBlock Φ k 1 ++ lift (.inl (.p 3)) :: padBlock Φ k 2) := by
            rw [hquiet (.inl .o1), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          exact not_wants_of_mem_suffix hk ho (by simp)
        · have heq : qbfPref Φ k (lift (.inl (.p 4))) =
              (lift (.inr (.inr (3, .out))) :: padBlock Φ k 0) ++
                μ.val (lift (.inl (.p 4))) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2) := by
            rw [hquiet (.inl (.p 4)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
          exact not_wants_of_pref_single hk hpad heq hw (hpout 3 _)
    · exact ih (modCtx_forall_body hctx) hpad hbits (fun z => hquiet (.inr (.inl z))) (hdi _) w x hw
    · fin_cases i
      · obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v .r0 s0 (fun p => .inr (.inr (0, p))) (by simp [findPort])
        refine port_quiet_stable hk (fun p => hctx.pref (.inr (.inr (0, p)))) hfg hgeq hpad hbits
          (fun p => hquiet (.inr (.inr (0, p)))) ?_ pv x hw
        have heq : qbfPref Φ k (lift (.inl .be)) =
            ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) ++
              μ.val (lift (.inl .be)) :: (padBlock Φ k 1 ++ [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2 ++
                lift (.inr (.inr (0, .ent))) :: (lift (.inr (.inr (1, .ent))) :: padBlock Φ k 3)) := by
          rw [hquiet (.inl .be), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_mem_suffix hk heq (by simp)
      · obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v .r1 s1 (fun p => .inr (.inr (1, p))) (by simp [findPort])
        refine port_quiet_stable hk (fun p => hctx.pref (.inr (.inr (1, p)))) hfg hgeq hpad hbits
          (fun p => hquiet (.inr (.inr (1, p)))) ?_ pv x hw
        have heq : qbfPref Φ k (lift (.inl .be)) =
            ([lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) ++
              μ.val (lift (.inl .be)) :: (padBlock Φ k 1 ++ [lift (.inl .mb0), lift (.inl .mb1)] ++ padBlock Φ k 2 ++
                lift (.inr (.inr (0, .ent))) :: (lift (.inr (.inr (1, .ent))) :: padBlock Φ k 3)) := by
          rw [hquiet (.inl .be), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_mem_suffix hk heq (by simp)
      · obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v .f01 0 (fun p => .inr (.inr (2, p))) (by simp [findPort])
        refine port_quiet_stable hk (fun p => hctx.pref (.inr (.inr (2, p)))) hfg hgeq hpad hbits
          (fun p => hquiet (.inr (.inr (2, p)))) ?_ pv x hw
        have heq : qbfPref Φ k (lift (.inl (.p 1))) =
            ([lift (.inl .o0)] ++ padBlock Φ k 0) ++
              μ.val (lift (.inl (.p 1))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 1))] ++ padBlock Φ k 2 ++
                lift (.inr (.inr (2, .ent))) :: padBlock Φ k 3) := by
          rw [hquiet (.inl (.p 1)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_mem_suffix hk heq (by simp)
      · obtain ⟨g, hfg, hgeq⟩ := hctx.port_spec v .f10 0 (fun p => .inr (.inr (3, p))) (by simp [findPort])
        refine port_quiet_stable hk (fun p => hctx.pref (.inr (.inr (3, p)))) hfg hgeq hpad hbits
          (fun p => hquiet (.inr (.inr (3, p)))) ?_ pv x hw
        have heq : qbfPref Φ k (lift (.inl (.p 3))) =
            ([lift (.inl .o1)] ++ padBlock Φ k 0) ++
              μ.val (lift (.inl (.p 3))) :: (padBlock Φ k 1 ++ [lift (.inl (.m 3))] ++ padBlock Φ k 2 ++
                lift (.inr (.inr (3, .ent))) :: padBlock Φ k 3) := by
          rw [hquiet (.inl (.p 3)), hctx.pref]; simp only [modPref, modRest, List.append_assoc, List.cons_append, List.nil_append]; try rfl
        exact not_wants_of_mem_suffix hk heq (by simp)

theorem mem_portVertList_exists {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {kind : PortKind} {s : ℕ} {pv : PortV} {x : QBFV Φ k}
    (h : x ∈ portVertList Φ k v kind s pv) : ∃ w : ModV (compileProg Φ), x = .inl (.mod w) := by
  unfold portVertList at h
  cases hfp : findPort (compileProg Φ) v kind s with
  | none => simp [hfp] at h
  | some f => simp [hfp] at h; exact ⟨f pv, h⟩

theorem bitPref_mid_split_safe {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    {b : ℕ} (h2 : 2 ≤ b) (hlt : b < bitLen Φ v - 1) :
    ∃ lmid ltail,
      qbfPref Φ k (bitV Φ k v b (by omega)) =
        (bitV Φ k v (b + 1) (by omega) :: lmid) ++
          bitV Φ k v (b - 1) (by omega) :: ltail ∧
      ∀ y ∈ lmid, (∃ p : PadV k, y = .inr p) ∨ (∃ w : ModV (compileProg Φ), y = .inl (.mod w)) := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have heq : qbfPref Φ k (bitV Φ k v b (by omega)) = bitPref Φ k ⟨v, ⟨b, by omega⟩⟩ := rfl
  rw [heq]; unfold bitPref; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hp : ∀ (c : Fin 4) y, y ∈ padBlock Φ k c →
      (∃ p : PadV k, y = .inr p) ∨ (∃ w : ModV (compileProg Φ), y = .inl (.mod w)) :=
    fun _ _ hy => Or.inl (mem_padBlock_exists hy)
  by_cases hge : 3 ≤ b
  · rw [dif_pos hge]
    by_cases hs : (b - 3) / 4 < numReads Φ v
    · rw [dif_pos hs]
      set pol := ((bitReads Φ v)[(b - 3) / 4]'hs).pol
      by_cases hc1 : (pol = false ∧ (b - 3) % 4 = 0) ∨ (pol = true ∧ (b - 3) % 4 = 1)
      · rw [if_pos hc1]
        exact ⟨padBlock Φ k 0,
          portVertList Φ k v (if pol = true then .r1 else .r0) ((b - 3) / 4) .c_ ++ padBlock Φ k 1,
          by simp [List.append_assoc], hp 0⟩
      · rw [if_neg hc1]
        by_cases hc2 : (pol = false ∧ (b - 3) % 4 = 1) ∨ (pol = true ∧ (b - 3) % 4 = 2)
        · rw [if_pos hc2]
          refine ⟨padBlock Φ k 0 ++
              portVertList Φ k v (if pol = true then .r1 else .r0) ((b - 3) / 4) .inp ++ padBlock Φ k 1,
            padBlock Φ k 2, by simp [List.append_assoc], ?_⟩
          intro y hy
          simp only [List.mem_append] at hy
          rcases hy with (hy | hy) | hy
          · exact hp 0 y hy
          · exact Or.inr (mem_portVertList_exists hy)
          · exact hp 1 y hy
        · rw [if_neg hc2]
          exact ⟨padBlock Φ k 0, padBlock Φ k 1, by simp [List.append_assoc], hp 0⟩
    · rw [dif_neg hs]
      exact ⟨padBlock Φ k 0, padBlock Φ k 1, by simp [List.append_assoc], hp 0⟩
  · rw [dif_neg hge]
    exact ⟨padBlock Φ k 0, padBlock Φ k 1, by simp [List.append_assoc], hp 0⟩

/-- No blocking pair touches any bit vertex when all bits are in `bitMatch0`, pads are at
`padMate`, and no blocking pair touches any module vertex. -/
theorem bit_match0_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (QBFV Φ k)}
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p))
    (hbits : BitsAt Φ k (fun _ => false) μ)
    (hmod : ∀ (w : ModV (compileProg Φ)) (y : QBFV Φ k),
      Wants Φ hk μ (.inl (.mod w)) y → ¬ Wants Φ hk μ y (.inl (.mod w)))
    (b : BitV Φ) (x : QBFV Φ k)
    (hw : Wants Φ hk μ (.inl (.bit b)) x) :
    ¬ Wants Φ hk μ x (.inl (.bit b)) := by
  rcases b with ⟨v, idx⟩
  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
  have hL : 6 ≤ bitLen Φ v := by omega
  have hLeven : bitLen Φ v % 2 = 0 := by omega
  have hmu_eq : ∀ j : Fin (bitLen Φ v),
      μ.val (.inl (.bit ⟨v, j⟩)) = .inl (.bit ⟨v, bitMatch0 Φ v j⟩) := fun j => by
    simpa using hbits v j
  have hlast_not_prev : ¬ Wants Φ hk μ (bitV Φ k v (bitLen Φ v - 1) (by omega))
      (bitV Φ k v (bitLen Φ v - 2) (by omega)) := by
    rintro ⟨_, hgap⟩
    have hm : μ.val (bitV Φ k v (bitLen Φ v - 1) (by omega)) = bitV Φ k v 0 (by omega) := by
      have h1 := hmu_eq ⟨bitLen Φ v - 1, by omega⟩
      have hbm : bitMatch0 Φ v ⟨bitLen Φ v - 1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp only [bitMatch0]; rw [dif_neg (by omega)]; simp
      simpa [bitV, hbm] using h1
    rw [hm] at hgap
    have heq : qbfPref Φ k (bitV Φ k v (bitLen Φ v - 1) (by omega)) =
        (portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0) ++
          bitV Φ k v (bitLen Φ v - 2) (by omega) :: [] ++
          bitV Φ k v 0 (by omega) :: padBlock Φ k 1 := by
      change bitPref Φ k ⟨v, ⟨bitLen Φ v - 1, _⟩⟩ = _
      unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; try rfl
    exact qbfRank_not_gap_pair hk heq (by simp; omega) hgap
  by_cases h0 : idx.val = 0
  · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx] at hw ⊢
    have hm : μ.val (.inl (.bit ⟨v, ⟨0, by omega⟩⟩)) = bitV Φ k v (bitLen Φ v - 1) (by omega) := by
      have h1 := hmu_eq ⟨0, by omega⟩
      have hbm : bitMatch0 Φ v ⟨0, by omega⟩ = ⟨bitLen Φ v - 1, by omega⟩ := by
        ext; simp only [bitMatch0, ↓reduceDIte]
      simpa [bitV, hbm] using h1
    have heq : qbfPref Φ k (.inl (.bit ⟨v, ⟨0, by omega⟩⟩)) =
        (portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0) ++
          μ.val (.inl (.bit ⟨v, ⟨0, by omega⟩⟩)) ::
            (padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++
              portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) := by
      rw [hm]; change bitPref Φ k ⟨v, ⟨0, _⟩⟩ = _
      unfold bitPref; dsimp only; rw [dif_pos rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; try rfl
    have hmem := wants_mem_prefix hk heq hw
    simp only [List.mem_append] at hmem
    rcases hmem with hmodv | hp
    · obtain ⟨w, rfl⟩ := mem_portVertList_exists hmodv
      exact fun hw' => hmod w _ hw' hw
    · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp
      exact not_wants_pad hk hpad p _
  · by_cases h1 : idx.val = 1
    · have hidx : idx = ⟨1, by omega⟩ := Fin.ext h1; rw [hidx] at hw ⊢
      have hm : μ.val (.inl (.bit ⟨v, ⟨1, by omega⟩⟩)) = bitV Φ k v 2 (by omega) := by
        have h1' := hmu_eq ⟨1, by omega⟩
        have hbm : bitMatch0 Φ v ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
          ext; simp only [bitMatch0]; rw [dif_neg (by omega), dif_neg (by omega)]; simp
        simpa [bitV, hbm] using h1'
      have heq : qbfPref Φ k (.inl (.bit ⟨v, ⟨1, by omega⟩⟩)) =
          μ.val (.inl (.bit ⟨v, ⟨1, by omega⟩⟩)) ::
            (padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 ++
              portVertList Φ k v .f01 0 .c_ ++ padBlock Φ k 2) := by
        rw [hm]; change bitPref Φ k ⟨v, ⟨1, _⟩⟩ = _
        unfold bitPref; dsimp only; rw [dif_neg (by omega)]; simp
      exact (not_wants_of_rank_one hk heq hw).elim
    · by_cases hlast : idx.val = bitLen Φ v - 1
      · have hidx : idx = ⟨bitLen Φ v - 1, by omega⟩ := Fin.ext hlast; rw [hidx] at hw ⊢
        have hm : μ.val (.inl (.bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)) = bitV Φ k v 0 (by omega) := by
          have h1' := hmu_eq ⟨bitLen Φ v - 1, by omega⟩
          have hbm : bitMatch0 Φ v ⟨bitLen Φ v - 1, by omega⟩ = ⟨0, by omega⟩ := by
            ext; simp only [bitMatch0]; rw [dif_neg (by omega)]; simp
          simpa [bitV, hbm] using h1'
        have heq : qbfPref Φ k (.inl (.bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)) =
            (portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++
              [bitV Φ k v (bitLen Φ v - 2) (by omega)]) ++
              μ.val (.inl (.bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)) :: padBlock Φ k 1 := by
          rw [hm]; change bitPref Φ k ⟨v, ⟨bitLen Φ v - 1, _⟩⟩ = _
          unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
          simp only [List.append_assoc, List.cons_append, List.nil_append]; try rfl
        have hmem := wants_mem_prefix hk heq hw
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hmodv | hp) | rfl
        · obtain ⟨w, rfl⟩ := mem_portVertList_exists hmodv
          exact fun hw' => hmod w _ hw' hw
        · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp
          exact not_wants_pad hk hpad p _
        · exact (hlast_not_prev hw).elim
      · have hge2 : 2 ≤ idx.val := by omega
        have hlt : idx.val < bitLen Φ v - 1 := by omega
        obtain ⟨lmid, ltail, hsplit, hsafe⟩ := bitPref_mid_split_safe v hge2 hlt
        have hbv : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) = bitV Φ k v idx.val idx.isLt := rfl
        by_cases hodd : idx.val % 2 = 1
        · have hm : μ.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val + 1) (by omega) := by
            have h1' := hmu_eq idx
            have hbm : bitMatch0 Φ v idx = ⟨idx.val + 1, by omega⟩ := by
              ext; simp only [bitMatch0]
              rw [dif_neg h0, dif_neg hlast, dif_pos hodd]
            simpa [bitV, hbm] using h1'
          have heq : qbfPref Φ k (bitV Φ k v idx.val idx.isLt) =
              μ.val (bitV Φ k v idx.val idx.isLt) ::
                (lmid ++ bitV Φ k v (idx.val - 1) (by omega) :: ltail) := by
            rw [hm]; simpa [List.cons_append] using hsplit
          exact (not_wants_of_rank_one hk heq hw).elim
        · have hm : μ.val (bitV Φ k v idx.val idx.isLt) = bitV Φ k v (idx.val - 1) (by omega) := by
            have h1' := hmu_eq idx
            have hbm : bitMatch0 Φ v idx = ⟨idx.val - 1, by omega⟩ := by
              ext; simp only [bitMatch0]
              rw [dif_neg h0, dif_neg hlast, dif_neg hodd]
            simpa [bitV, hbm] using h1'
          have heq : qbfPref Φ k (bitV Φ k v idx.val idx.isLt) =
              (bitV Φ k v (idx.val + 1) (by omega) :: lmid) ++
                μ.val (bitV Φ k v idx.val idx.isLt) :: ltail := by
            rw [hm]; exact hsplit
          have hmem := wants_mem_prefix hk heq hw
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmid
          · by_cases hlast2 : idx.val + 1 = bitLen Φ v - 1
            · have he1 : bitV Φ k v (idx.val + 1) (by omega) = bitV Φ k v (bitLen Φ v - 1) (by omega) :=
                bitV_congr hlast2
              have he2 : bitV Φ k v idx.val idx.isLt = bitV Φ k v (bitLen Φ v - 2) (by omega) :=
                bitV_congr (by omega)
              rw [hbv, he1, he2]; exact hlast_not_prev
            · have hge2' : 2 ≤ idx.val + 1 := by omega
              have hlt' : idx.val + 1 < bitLen Φ v - 1 := by omega
              obtain ⟨lmid', ltail', hsplit', _⟩ := bitPref_mid_split_safe v hge2' hlt'
              have hm' : μ.val (bitV Φ k v (idx.val + 1) (by omega)) =
                  bitV Φ k v (idx.val + 1 + 1) (by omega) := by
                have h1' := hmu_eq ⟨idx.val + 1, by omega⟩
                have hbm : bitMatch0 Φ v ⟨idx.val + 1, by omega⟩ = ⟨idx.val + 1 + 1, by omega⟩ := by
                  ext; simp only [bitMatch0]
                  rw [dif_neg (by omega), dif_neg hlast2, dif_pos (by omega)]
                simpa [bitV, hbm] using h1'
              have heq' : qbfPref Φ k (bitV Φ k v (idx.val + 1) (by omega)) =
                  μ.val (bitV Φ k v (idx.val + 1) (by omega)) ::
                    (lmid' ++ bitV Φ k v (idx.val + 1 - 1) (by omega) :: ltail') := by
                rw [hm']; simpa [List.cons_append] using hsplit'
              exact not_wants_of_rank_one hk heq'
          · rcases hsafe x hmid with ⟨p, rfl⟩ | ⟨w, rfl⟩
            · exact not_wants_pad hk hpad p _
            · exact fun hw' => hmod w _ hw' hw

theorem kReachable_isAcceptable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (hr : KReachable G rank k μ μ') : IsAcceptable G μ' := by
  induction hr with
  | refl => exact hacc
  | tail _ hstep _ => exact hstep.isAcceptable_right

/-- Stability of the final matching reached by `root_reach_fin`. -/
theorem root_fin_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hm_src : μ.val (.inl (.root .src)) = .inl (.root .mr))
    (hm_mr : μ.val (.inl (.root .mr)) = .inl (.root .src))
    (hm_rr : μ.val (.inl (.root .rr)) = .inl (.root .fin))
    (hm_fin : μ.val (.inl (.root .fin)) = .inl (.root .rr))
    (hquiet : ModQuiet (fun w => .inl (.mod w)) μ)
    (hbits : BitsAt Φ k (fun _ => false) μ)
    (hpad : ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p)) :
    IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ := by
  refine ⟨hacc, fun u v hb => ?_⟩
  have hwu : Wants Φ hk μ u v := ⟨hb.1, hb.2.2.1⟩
  have hwv : Wants Φ hk μ v u := ⟨hb.1.symm, hb.2.2.2⟩
  have hsrc : ∀ x, ¬ Wants Φ hk μ (.inl (.root .src)) x :=
    fun _ => not_wants_of_rank_one hk (by rw [hm_src]; rfl)
  have hmr : ∀ x, ¬ Wants Φ hk μ (.inl (.root .mr)) x :=
    fun _ => not_wants_of_rank_two hk (by rw [hm_mr]; rfl)
  have hfin : ∀ x, ¬ Wants Φ hk μ (.inl (.root .fin)) x :=
    fun _ => not_wants_of_rank_one hk (by rw [hm_fin]; rfl)
  have hmod : ∀ (w : ModV (compileProg Φ)) (y : QBFV Φ k),
      Wants Φ hk μ (.inl (.mod w)) y → ¬ Wants Φ hk μ y (.inl (.mod w)) :=
    mod_quiet_stable hk (compileProg Φ) (modCtx_top Φ k) hpad hbits hquiet (hsrc _)
  have hout : ¬ Wants Φ hk μ (.inl (.mod (ModV.out (compileProg Φ)))) (.inl (.root .rr)) :=
    mod_quiet_out_not_wants_ret hk (compileProg Φ) (modCtx_top Φ k) hquiet
  rcases u with uc | p
  · rcases uc with r | w | b
    · cases r with
      | src => exact hsrc v hwu
      | mr => exact hmr v hwu
      | fin => exact hfin v hwu
      | rr =>
        have heq : qbfPref Φ k (.inl (.root .rr)) =
            ([.inl (.mod (ModV.out (compileProg Φ)))] ++ padBlock Φ k 0 ++
              [.inl (.root .mr)] ++ padBlock Φ k 1) ++
              μ.val (.inl (.root .rr)) :: padBlock Φ k 2 := by
          rw [hm_rr]; change rootPref Φ k .rr = _
          simp only [rootPref, List.append_assoc, List.cons_append, List.nil_append]
        have hmem := wants_mem_prefix hk heq hwu
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((rfl | hp) | rfl) | hp
        · exact hout hwv
        · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp; exact not_wants_pad hk hpad p _ hwv
        · exact hmr _ hwv
        · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp; exact not_wants_pad hk hpad p _ hwv
      | fin0 =>
        have hmem : v ∈ [.inl (.root .fin)] ++ padBlock Φ k 0 := hwu.1
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | hp
        · exact hfin _ hwv
        · obtain ⟨p, rfl⟩ := mem_padBlock_exists hp; exact not_wants_pad hk hpad p _ hwv
    · exact hmod w v hwu hwv
    · exact bit_match0_stable hk hpad hbits hmod b v hwu hwv
  · exact not_wants_pad hk hpad p v hwu

/-- Completeness: if `Φ.eval = true`, a `k`-stable matching is reachable from `qbfStart`. -/
theorem reach_qbf_complete (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (h : Φ.eval = true) :
    ∃ μ', KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
          IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ' := by
  obtain ⟨μ', hr, hm_src, hm_mr, hm_rr, hm_fin, _, hquiet, hbits, hpad⟩ :=
    root_reach_fin Φ hk h
  exact ⟨μ', hr, root_fin_stable hk (kReachable_isAcceptable (qbfStart_isAcceptable Φ hk) hr)
    hm_src hm_mr hm_rr hm_fin hquiet hbits hpad⟩

end Roommates.Convergence.ReachQBF
