/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Stability, Single-Divorce, and Bit/Port/Unwind Step Lemmas (`inv_stable`, `inv_no_double_divorce`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module proves `inv_stable` (a `k`-stable matching satisfying `Inv` certifies
`ModSound`), `inv_no_double_divorce`, and single-step invariant preservation for bit, port,
diversion, and unwinding steps, used in `Convergence.ReachQBFSoundAct` and
`Convergence.ReachQBFSoundEnd`.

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

import Convergence.ReachQBFSoundInv

namespace Roommates.Convergence.ReachQBF

open Roommates
open Roommates.Complexity
-- Section 7: Stability Implies Soundness (`inv_stable`)

/-- Agent `u` wants to improve by at least `k` to neighbor `v` under matching `μ`. -/
def SWants (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (μ : Matching (QBFV Φ k)) (u v : QBFV Φ k) : Prop :=
  v ∈ qbfPref Φ k u ∧ qbfRank Φ hk u v + k ≤ qbfRank Φ hk u (μ.val u)

theorem isKBlockingPair_iff_swants (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} :
    IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ u v ↔
      SWants Φ hk μ u v ∧ SWants Φ hk μ v u := by
  constructor
  · rintro ⟨hadj, _, hu, hv⟩
    exact ⟨⟨hadj, hu⟩, ⟨(qbfGraph Φ hk).symm hadj, hv⟩⟩
  · rintro ⟨⟨huv, hu⟩, ⟨_, hv⟩⟩
    refine ⟨huv, ?_, hu, hv⟩
    intro heq; rw [heq] at hu; omega

theorem not_stable_of_swants {Φ : QBF} {k : ℕ} {hk : 2 ≤ k} {μ : Matching (QBFV Φ k)}
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) {u v : QBFV Φ k}
    (hu : SWants Φ hk μ u v) (hv : SWants Φ hk μ v u) : False :=
  hstab.2 u v ((isKBlockingPair_iff_swants Φ hk).mpr ⟨hu, hv⟩)

theorem swants_of_single {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} {l1 l2 : List (QBFV Φ k)}
    (hu : μ.val u = u) (heq : qbfPref Φ k u = l1 ++ v :: l2) (hgap : k ≤ l2.length + 1) :
    SWants Φ hk μ u v := by
  refine ⟨by rw [heq]; simp, ?_⟩
  rw [hu]; exact qbfRank_gap_self hk heq hgap

theorem swants_of_gap {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} {l1 l2 l3 : List (QBFV Φ k)}
    (heq : qbfPref Φ k u = l1 ++ v :: l2 ++ μ.val u :: l3) (hgap : k ≤ l2.length + 1) :
    SWants Φ hk μ u v :=
  ⟨by rw [heq]; simp, qbfRank_gap_pair hk heq hgap⟩

theorem modReturned_modSound {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ : Matching (QBFV Φ k)}
    (h : ModReturned Φ k M caller ret lift a_in a μ) : ModSound M a_in a := by
  cases M with
  | noop => exact h.1
  | fail => exact h.elim
  | port v kind slot => cases kind <;> exact h.1
  | seq2 m0 m1 => exact h.1
  | choice m0 m1 => exact h.1
  | forallVar v s0 s1 body => exact h.1

theorem modUnwind_modSound {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (h : ModUnwind Φ k M ret lift div a_in a br τ μ) : ModSound M a_in a := by
  cases M with
  | noop => exact h.2.2.1
  | fail => exact h.elim
  | port v kind slot => exact h.1
  | seq2 m0 m1 => exact h.2.2.1
  | choice m0 m1 => exact h.2.2.1
  | forallVar v s0 s1 body => exact h.2.2.1

theorem sinkCyc_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {entry τ : QBFV Φ k}
    {lift : SinkV → QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpref : ∀ s, qbfPref Φ k (lift s) = sinkPref Φ k entry lift s)
    (hcyc : SinkCyc entry lift τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  rcases hcyc with ⟨_, (⟨_, ha, hbc⟩ | ⟨_, hb, hac⟩ | ⟨_, hc, hab⟩)⟩
  · refine not_stable_of_swants hstab (u := lift .a) (v := lift .b) ?_ ?_
    · exact swants_of_single hk ha
        (by rw [hpref .a]; change _ = ([lift .d, lift .c] ++ padBlock Φ k 0) ++ lift .b :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .b, hbc]; change _ = [] ++ lift .a :: padBlock Φ k 0 ++ lift .c :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · refine not_stable_of_swants hstab (u := lift .b) (v := lift .c) ?_ ?_
    · exact swants_of_single hk hb
        (by rw [hpref .b]; change _ = (lift .a :: padBlock Φ k 0) ++ lift .c :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · have hca : μ.val (lift .c) = lift .a := match_symm hac
      exact swants_of_gap hk
        (by rw [hpref .c, hca]; change _ = [] ++ lift .b :: padBlock Φ k 0 ++ lift .a :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · refine not_stable_of_swants hstab (u := lift .c) (v := lift .a) ?_ ?_
    · exact swants_of_single hk hc
        (by rw [hpref .c]; change _ = (lift .b :: padBlock Φ k 0) ++ lift .a :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .a, hab]; change _ = [lift .d] ++ lift .c :: padBlock Φ k 0 ++ lift .b :: padBlock Φ k 1; simp [sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)

theorem portDiv_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {caller ret tv tu τ : QBFV Φ k}
    {lift : PortV → QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpref : ∀ pv, qbfPref Φ k (lift pv) = portPref Φ k caller ret tv tu lift pv)
    (hdiv : PortDiv lift tu τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  rcases hdiv with ⟨_, _, _, _, _, (⟨_, hh, heq, _⟩ | ⟨_, hq, _, htq⟩ | ⟨_, hcyc⟩)⟩
  · refine not_stable_of_swants hstab (u := lift .h) (v := lift .e) ?_ ?_
    · exact swants_of_single hk hh
        (by rw [hpref .h]; change _ = (lift .c_ :: padBlock Φ k 0) ++ lift .e :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .e, heq]; change _ = [] ++ lift .h :: padBlock Φ k 0 ++ lift .q :: (lift .d :: padBlock Φ k 1); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · refine not_stable_of_swants hstab (u := lift .q) (v := lift (.tq .d)) ?_ ?_
    · exact swants_of_single hk hq
        (by rw [hpref .q]; change _ = ([lift .e] ++ padBlock Φ k 0 ++ [lift .s]) ++ lift (.tq .d) :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref (.tq .d), htq.1]; change _ = [] ++ lift .q :: padBlock Φ k 0 ++ lift (.tq .a) :: padBlock Φ k 1; simp [portPref, sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · exact sinkCyc_not_stable hk (fun s => hpref (.tq s)) hcyc hstab

theorem portCoreGeom_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {caller ret tv tu τ : QBFV Φ k}
    {lift : PortV → QBFV Φ k} {pk : PortCoreKind} {μ : Matching (QBFV Φ k)}
    (hpref : ∀ pv, qbfPref Φ k (lift pv) = portPref Φ k caller ret tv tu lift pv)
    (hgeom : PortCoreGeom tv tu lift pk τ μ)
    (hnb : pk ≠ .inBit ∧ pk ≠ .cBit)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  cases pk with
  | sSing =>
    rcases hgeom with ⟨_, hs, hx, _, _, _, _⟩
    refine not_stable_of_swants hstab (u := lift .s) (v := lift .x) ?_ ?_
    · exact swants_of_single hk hs
        (by rw [hpref .s]; change _ = ([lift .q] ++ padBlock0m1 Φ k ++ [lift .ent]) ++ lift .x :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .x, hx]; change _ = [] ++ lift .s :: padBlock Φ k 0 ++ lift .inp :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | inSing =>
    rcases hgeom with ⟨_, hin, _, _, _, htin, _⟩
    refine not_stable_of_swants hstab (u := lift .inp) (v := lift (.tin .d)) ?_ ?_
    · exact swants_of_single hk hin
        (by rw [hpref .inp]; change _ = ([lift .x] ++ padBlock Φ k 0 ++ [tv]) ++ lift (.tin .d) :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref (.tin .d), htin.1]; change _ = [] ++ lift .inp :: padBlock Φ k 0 ++ lift (.tin .a) :: padBlock Φ k 1; simp [portPref, sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | tinCyc => exact sinkCyc_not_stable hk (fun s => hpref (.tin s)) hgeom.1 hstab
  | inBit => exact absurd rfl hnb.1
  | hSing =>
    rcases hgeom with ⟨_, hh, _, _, _, he, _, _⟩
    refine not_stable_of_swants hstab (u := lift .h) (v := lift .e) ?_ ?_
    · exact swants_of_single hk hh
        (by rw [hpref .h]; change _ = (lift .c_ :: padBlock Φ k 0) ++ lift .e :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .e, he]; change _ = [] ++ lift .h :: padBlock Φ k 0 ++ lift .q :: (lift .d :: padBlock Φ k 1); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | qSing =>
    rcases hgeom with ⟨_, hq, _, _, _, _, _, htq⟩
    refine not_stable_of_swants hstab (u := lift .q) (v := lift (.tq .d)) ?_ ?_
    · exact swants_of_single hk hq
        (by rw [hpref .q]; change _ = ([lift .e] ++ padBlock Φ k 0 ++ [lift .s]) ++ lift (.tq .d) :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref (.tq .d), htq.1]; change _ = [] ++ lift .q :: padBlock Φ k 0 ++ lift (.tq .a) :: padBlock Φ k 1; simp [portPref, sinkPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | tqCyc => exact sinkCyc_not_stable hk (fun s => hpref (.tq s)) hgeom.1 hstab
  | xSing =>
    rcases hgeom with ⟨_, hx, _, hin, _, _, _, _⟩
    refine not_stable_of_swants hstab (u := lift .x) (v := lift .inp) ?_ ?_
    · exact swants_of_single hk hx
        (by rw [hpref .x]; change _ = (lift .s :: padBlock Φ k 0) ++ lift .inp :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .inp, hin]; change _ = [] ++ lift .x :: padBlock Φ k 0 ++ tv :: (lift (.tin .d) :: padBlock Φ k 1); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | cBit => exact absurd rfl hnb.2
  | cSing =>
    rcases hgeom with ⟨_, hc, _, _, hh, _, _⟩
    refine not_stable_of_swants hstab (u := lift .c_) (v := lift .h) ?_ ?_
    · exact swants_of_single hk hc
        (by rw [hpref .c_]; change _ = (tu :: padBlock Φ k 0) ++ lift .h :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .h, hh]; change _ = [] ++ lift .c_ :: padBlock Φ k 0 ++ lift .e :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | eSing =>
    rcases hgeom with ⟨_, he, hq, _, _, _, _⟩
    refine not_stable_of_swants hstab (u := lift .e) (v := lift .q) ?_ ?_
    · exact swants_of_single hk he
        (by rw [hpref .e]; change _ = (lift .h :: padBlock Φ k 0) ++ lift .q :: (lift .d :: padBlock Φ k 1); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .q, hq]; change _ = [] ++ lift .e :: padBlock Φ k 0 ++ lift .s :: (lift (.tq .d) :: padBlock Φ k 1); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)

theorem findPort_pref {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    (hctx : ModCtx Φ k M caller ret lift)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ} {f : PortV → ModV M}
    (hf : findPort M v kind slot = some f) :
    ∃ pc pr, ∀ pv, qbfPref Φ k (lift (f pv)) =
      portPref Φ k pc pr (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => lift (f p)) pv := by
  induction M generalizing caller ret with
  | noop => simp [findPort] at hf
  | fail => simp [findPort] at hf
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩
    cases hf
    exact ⟨caller, ret, fun pv => hctx.pref pv⟩
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind slot with
    | some g =>
      rw [h0] at hf; cases hf
      exact ih0 (modCtx_seq0 hctx) h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind slot with
      | none => rw [h1] at hf; cases hf
      | some g =>
        rw [h1] at hf; cases hf
        exact ih1 (modCtx_seq1 hctx) h1
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind slot with
    | some g =>
      rw [h0] at hf; cases hf
      exact ih0 (modCtx_choice0 hctx) h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind slot with
      | none => rw [h1] at hf; cases hf
      | some g =>
        rw [h1] at hf; cases hf
        exact ih1 (modCtx_choice1 hctx) h1
  | forallVar v' s0 s1 body ih =>
    rcases findPort_forallVar_cases hf with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨lift (.inl .be), lift (.inl .o0), fun pv => hctx.pref (.inr (.inr (0, pv)))⟩
    · exact ⟨lift (.inl .be), lift (.inl .o1), fun pv => hctx.pref (.inr (.inr (1, pv)))⟩
    · exact ⟨lift (.inl (.p 1)), lift (.inl (.p 2)), fun pv => hctx.pref (.inr (.inr (2, pv)))⟩
    · exact ⟨lift (.inl (.p 3)), lift (.inl (.p 4)), fun pv => hctx.pref (.inr (.inr (3, pv)))⟩
    · exact ih (modCtx_forall_body hctx) hg

theorem findPort_modQuietDiv {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)} {a : Fin Φ.qprefix.length → Bool}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hq : ModQuietDiv Φ k M lift div a τ μ)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ} {f : PortV → ModV M}
    (hf : findPort M v kind slot = some f) :
    PortQuietDiv Φ k v kind slot (fun pv => lift (f pv)) div τ μ := by
  induction M with
  | noop => simp [findPort] at hf
  | fail => simp [findPort] at hf
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩; cases hf; exact hq
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind slot with
    | some g => rw [h0] at hf; cases hf; exact ih0 hq.2.2.2.1 h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind slot with
      | none => rw [h1] at hf; cases hf
      | some g => rw [h1] at hf; cases hf; exact ih1 hq.2.2.2.2 h1
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind slot with
    | some g => rw [h0] at hf; cases hf; exact ih0 hq.2.2.1 h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind slot with
      | none => rw [h1] at hf; cases hf
      | some g => rw [h1] at hf; cases hf; exact ih1 hq.2.2.2 h1
  | forallVar v' s0 s1 body ih =>
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, hqb, hp0, hp1, hp2, hp3⟩
    rcases findPort_forallVar_cases hf with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact ih hqb hg

theorem portCore_c_eq_h_of_inOnly {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {lift : PortV → QBFV Φ k} {pk : PortCoreKind} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)} {req : BitReq Φ}
    (hgeom : PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift pk τ μ)
    (hbr : some req = pk.bitReq ⟨v, kind, slot⟩) (hmode : req.mode = .inOnly) :
    μ.val (lift .c_) = lift .h := by
  cases pk with
  | inBit => exact match_symm hgeom.2.2.1
  | _ => simp [PortCoreKind.bitReq] at hbr; try (rcases hbr with rfl; cases hmode)

theorem findPort_modUnwind_of_br_some {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hu : ModUnwind Φ k M ret lift div a_in a (some req) τ μ)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ} {f : PortV → ModV M}
    (hf : findPort M v kind slot = some f) :
    (req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly → μ.val (lift (f .c_)) = lift (f .h))) ∨
    PortQuietDiv Φ k v kind slot (fun pv => lift (f pv)) div τ μ := by
  cases M with
  | noop => cases hu.2.1
  | fail => exact hu.elim
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩; cases hf
    rcases hu with ⟨_, _, h1 | h2 | ⟨_, pk, hgeom, hbr, _⟩⟩
    · cases h1.2.1
    · cases h2.2.1
    · have hpid : req.pid = ⟨v', k', s'⟩ := by
        cases pk <;> simp [PortCoreKind.bitReq] at hbr <;> cases hbr <;> rfl
      exact Or.inl ⟨hpid, fun hm => portCore_c_eq_h_of_inOnly hgeom hbr hm⟩
  | seq2 m0 m1 => cases hu.2.1
  | choice m0 m1 => cases hu.2.1
  | forallVar v' s0 s1 body => cases hu.2.1

theorem findPort_portActive_of_br_some {Φ : QBF} {k : ℕ}
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (ha : PortActive Φ k v kind slot caller lift div a_in a (some req) τ μ) :
    req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly → μ.val (lift .c_) = lift .h) := by
  rcases ha with ⟨_, h1 | ⟨_, pk, hgeom, _, hbr, _⟩⟩
  · cases h1.2.1
  · have hpid : req.pid = ⟨v, kind, slot⟩ := by
      cases pk <;> simp [PortCoreKind.bitReq] at hbr <;> cases hbr <;> rfl
    exact ⟨hpid, fun hm => portCore_c_eq_h_of_inOnly hgeom hbr hm⟩

theorem findPort_portUnwind_of_br_some {Φ : QBF} {k : ℕ}
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hu : PortUnwind Φ k v kind slot ret lift div a_in a (some req) τ μ) :
    req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly → μ.val (lift .c_) = lift .h) := by
  rcases hu with ⟨_, _, h1 | h2 | ⟨_, pk, hgeom, hbr, _⟩⟩
  · cases h1.2.1
  · cases h2.2.1
  · have hpid : req.pid = ⟨v, kind, slot⟩ := by
      cases pk <;> simp [PortCoreKind.bitReq] at hbr <;> cases hbr <;> rfl
    exact ⟨hpid, fun hm => portCore_c_eq_h_of_inOnly hgeom hbr hm⟩

theorem findPort_forallDispStage_of_br_some {Φ : QBF} {k : ℕ}
    {v' : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {lift : ModV (.forallVar v' s0 s1 body) → QBFV Φ k}
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    {div : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {req : BitReq Φ} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)} {bodyActive : Prop}
    (hs : ForallDispStage Φ k v' s0 s1 body lift val pc mc pr mbm om mbo oo
            im io kmain kother smain sother div a_stage a (some req) τ μ bodyActive)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (.forallVar v' s0 s1 body)}
    (hba : bodyActive → ∀ g, findPort body v kind slot = some g →
      (req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly →
        μ.val (lift (.inr (.inl (g .c_)))) = lift (.inr (.inl (g .h))))) ∨
      PortQuietDiv Φ k v kind slot (fun pv => lift (.inr (.inl (g pv)))) div τ μ)
    (hmap : (im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ smain = s0 ∧ kother = .r1 ∧ sother = s1) ∨
            (im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ smain = s1 ∧ kother = .r0 ∧ sother = s0))
    (hf : findPort (.forallVar v' s0 s1 body) v kind slot = some f) :
    (req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly → μ.val (lift (f .c_)) = lift (f .h))) ∨
    PortQuietDiv Φ k v kind slot (fun pv => lift (f pv)) div τ μ := by
  rcases hs with ⟨_, hq2, hq3, hmain | hfin⟩
  · rcases hmain with ⟨_, _, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10⟩
    · cases h1.2.1
    · rcases h2 with ⟨_, _, _, _, hq0, hq1, hact⟩
      rcases findPort_forallVar_cases hf with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
      · exact Or.inr hq0
      · exact Or.inr hq1
      · exact Or.inr hq2
      · exact Or.inr hq3
      · exact hba hact g hg
    · cases h3.2.1
    · rcases h4 with ⟨_, _, _, _, hunw, hq0, hq1⟩
      rcases findPort_forallVar_cases hf with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
      · exact Or.inr hq0
      · exact Or.inr hq1
      · exact Or.inr hq2
      · exact Or.inr hq3
      · exact findPort_modUnwind_of_br_some body hunw hg
    · cases h5.2.1
    · rcases h6 with ⟨_, _, _, _, _, hqb, hqo, hpa⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr hqo
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hqo
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
    · rcases h7 with ⟨_, _, _, _, _, hqb, hqm, hpa⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hqm
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr hqm
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
    · cases h8.2.1
    · rcases h9 with ⟨_, _, _, _, _, hpu, hqb, hqo⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inl (findPort_portUnwind_of_br_some hpu)
        · exact Or.inr hqo
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hqo
        · exact Or.inl (findPort_portUnwind_of_br_some hpu)
        · exact Or.inr hq2
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
    · cases h10.2.1
  · cases hfin.2.1

theorem findPort_modActive_of_br_some {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (ha : ModActive Φ k M caller ret lift div a_in a (some req) τ μ)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ} {f : PortV → ModV M}
    (hf : findPort M v kind slot = some f) :
    (req.pid = ⟨v, kind, slot⟩ ∧ (req.mode = .inOnly → μ.val (lift (f .c_)) = lift (f .h))) ∨
    PortQuietDiv Φ k v kind slot (fun pv => lift (f pv)) div τ μ := by
  induction M generalizing caller ret a_in a with
  | noop => cases ha.2.1
  | fail => cases ha.2.1
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩; cases hf
    exact Or.inl (findPort_portActive_of_br_some ha)
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    rcases ha with ⟨_, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9⟩
    · cases h1.2.1
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact ih0 h2.2.2.2.1 h0
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m1 h2.2.2.2.2 h1')
    · cases h3.2.1
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact findPort_modUnwind_of_br_some m0 h4.2.2.2.1 h0
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m1 h4.2.2.2.2 h1')
    · cases h5.2.1
    · rcases h6 with ⟨_, _, _, hq0, _, _, ha1⟩
      cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m0 hq0 h0)
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact ih1 ha1 h1'
    · cases h7.2.1
    · rcases h8 with ⟨_, _, _, hq0, _, _, hu1⟩
      cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m0 hq0 h0)
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact findPort_modUnwind_of_br_some m1 hu1 h1'
    · cases h9.2.1
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    rcases ha with ⟨_, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8⟩
    · cases h1.2.1
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact ih0 h2.2.2.1 h0
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m1 h2.2.2.2 h1')
    · cases h3.2.1
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact findPort_modUnwind_of_br_some m0 h4.2.2.1 h0
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m1 h4.2.2.2 h1')
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m0 h5.2.2.2 h0)
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact ih1 h5.2.2.1 h1'
    · cases h6.2.1
    · cases h0 : findPort m0 v kind slot with
      | some g => rw [h0] at hf; cases hf; exact Or.inr (findPort_modQuietDiv m0 h7.2.2.2 h0)
      | none =>
        rw [h0] at hf
        cases h1' : findPort m1 v kind slot with
        | none => rw [h1'] at hf; cases hf
        | some g => rw [h1'] at hf; cases hf; exact findPort_modUnwind_of_br_some m1 h7.2.2.1 h1'
    · cases h8.2.1
  | forallVar v' s0 s1 body ih =>
    rcases ha with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩
    · cases h1.2.1
    · rcases h2 with ⟨_, _, _, hs⟩
      exact findPort_forallDispStage_of_br_some hs (fun hba g hg => ih hba hg)
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hf
    · rcases h3 with ⟨_, _, _, _, a1, _, _, h3a | h3b | h3c | h3d | h3e⟩
      · cases h3a.2.1
      · rcases h3b with ⟨_, _, hqb, hq0, hq1, hq3, hpa⟩
        rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hq0
        · exact Or.inr hq1
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · cases h3c.2.1
      · rcases h3d with ⟨_, _, hqb, hq0, hq1, hq3, hpu⟩
        rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hq0
        · exact Or.inr hq1
        · exact Or.inl (findPort_portUnwind_of_br_some hpu)
        · exact Or.inr hq3
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · cases h3e.2.1
    · rcases h4 with ⟨_, _, _, a1, _, _, hs⟩
      exact findPort_forallDispStage_of_br_some hs (fun hba g hg => ih hba hg)
        (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hf
    · rcases h5 with ⟨_, _, _, _, a1, a3, _, _, _, _, h5a | h5b | h5c | h5d | h5e⟩
      · cases h5a.2.1
      · rcases h5b with ⟨_, _, hqb, hq0, hq1, hq2, hpa⟩
        rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hq0
        · exact Or.inr hq1
        · exact Or.inr hq2
        · exact Or.inl (findPort_portActive_of_br_some hpa)
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · cases h5c.2.1
      · rcases h5d with ⟨_, _, hqb, hq0, hq1, hq2, hpu⟩
        rcases findPort_forallVar_cases hf with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Or.inr hq0
        · exact Or.inr hq1
        · exact Or.inr hq2
        · exact Or.inl (findPort_portUnwind_of_br_some hpu)
        · exact Or.inr (findPort_modQuietDiv body hqb hg)
      · cases h5e.2.1

theorem bitSplitMate_pred_of_lt {L a_i b_i : ℕ} (hLeven : L % 2 = 0)
    (ha : a_i < L) (hb : b_i < L) (hpar : a_i % 2 ≠ b_i % 2)
    (hb2 : 2 ≤ b_i) (hne : b_i - 1 ≠ a_i) :
    bitSplitMate L a_i b_i (b_i - 1) = b_i - 2 := by
  unfold bitSplitMate; dsimp only
  have hd_eq : (b_i - 1 + L - a_i) % L + 1 = (b_i + L - a_i) % L := by
    by_cases hlt : a_i < b_i - 1
    · have h1 : (b_i - 1 + L - a_i) % L = b_i - 1 - a_i := by
        rw [show b_i - 1 + L - a_i = (b_i - 1 - a_i) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b_i + L - a_i) % L = b_i - a_i := by
        rw [show b_i + L - a_i = (b_i - a_i) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : b_i < a_i := by omega
      have h1 : (b_i - 1 + L - a_i) % L = b_i - 1 + L - a_i := Nat.mod_eq_of_lt (by omega)
      have h2 : (b_i + L - a_i) % L = b_i + L - a_i := Nat.mod_eq_of_lt (by omega)
      omega
  have hdb_odd : (b_i + L - a_i) % L % 2 = 1 := by
    by_cases hlt : a_i < b_i
    · have h2 : (b_i + L - a_i) % L = b_i - a_i := by
        rw [show b_i + L - a_i = (b_i - a_i) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h2 : (b_i + L - a_i) % L = b_i + L - a_i := Nat.mod_eq_of_lt (by omega)
      omega
  have hcond : ¬(((b_i - 1 + L - a_i) % L < (b_i + L - a_i) % L ∧ (b_i - 1 + L - a_i) % L % 2 = 1) ∨
      ((b_i + L - a_i) % L < (b_i - 1 + L - a_i) % L ∧ (b_i - 1 + L - a_i) % L % 2 = 0)) := by
    omega
  rw [if_neg hcond]
  rw [show b_i - 1 + L - 1 = (b_i - 2) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bitInv_split_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {div : Option (PortId Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hroot : RootInv Φ k a (some req) div τ μ)
    (hbit : BitInv Φ k a (some req) div τ μ)
    (hmode : req.mode = .inOnly ∨ req.mode = .cOnly)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  have hport : ∀ (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
      (g : PortV → ModV (compileProg Φ)), findPort (compileProg Φ) v kind slot = some g →
      (req.pid = ⟨v, kind, slot⟩ ∧
        (req.mode = .inOnly → μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)))) ∨
      PortQuietDiv Φ k v kind slot (fun pv => .inl (.mod (g pv))) div τ μ := by
    intro v kind slot g hg
    rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
    · cases h1.2.1
    · cases h2.2.1
    · cases h3.2.1
    · cases h4.2.1
    · exact findPort_modActive_of_br_some (compileProg Φ) h5.2.2.2.choose_spec hg
    · exact findPort_modUnwind_of_br_some (compileProg Φ) h6.2.2.2.choose_spec hg
  set v := req.pid.v
  have hbv := hbit.2 v
  dsimp only at hbv
  rw [if_pos rfl] at hbv
  rcases hbv with ⟨a_i, b_i, hb, hsplit, hord, hbody⟩
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  -- Eliminate `div = some dpid` and extract `div = none` + `b_i` single
  have hsing_and_div : div = none ∧ μ.val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb := by
    have elimDiv : ∀ dpid : PortId Φ, div = some dpid → dpid ≠ req.pid →
        (∃ g, findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g) → False := by
      rintro dpid hdiv hne ⟨g, hg⟩
      rcases hport dpid.v dpid.kind dpid.slot g hg with ⟨hpid, _⟩ | hqd
      · exact hne hpid.symm
      · rw [PortQuietDiv, if_pos hdiv] at hqd
        obtain ⟨pc, pr, hpref⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
        exact portDiv_not_stable hk hpref hqd hstab
    rcases hmode with hm | hm <;> rw [hm] at hbody
    · rcases hbody.2 with ⟨hd, _, hs⟩ | ⟨dpid, hd, _, hne, _, g, hg, _⟩
      · exact ⟨hd, hs⟩
      · exact (elimDiv dpid hd hne ⟨g, hg⟩).elim
    · rcases hbody.2 with ⟨hd, _, hs⟩ | ⟨dpid, hd, _, hne, _, g, hg, _⟩
      · exact ⟨hd, hs⟩
      · exact (elimDiv dpid hd hne ⟨g, hg⟩).elim
  rcases hsing_and_div with ⟨hdiv_none, hbsing⟩
  have hc_eq_h : ∀ (kind : PortKind) (slot : ℕ) (g : PortV → ModV (compileProg Φ)),
      findPort (compileProg Φ) v kind slot = some g →
      (req.mode = .inOnly ∨ req.pid ≠ ⟨v, kind, slot⟩) →
      μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)) := by
    intro kind slot g hg hok
    rcases hport v kind slot g hg with ⟨hpid, himp⟩ | hqd
    · rcases hok with hm | hne
      · exact himp hm
      · exact absurd hpid hne
    · rw [PortQuietDiv, hdiv_none, if_neg (by simp)] at hqd
      exact hqd .c_
  by_cases hb2 : 2 ≤ b_i
  · -- Case `b_i ≥ 2`: `(bitV v b_i, bitV v (b_i - 1))` blocks
    have hu_w : SWants Φ hk μ (bitV Φ k v b_i hb) (bitV Φ k v (b_i - 1) (by omega)) := by
      have hpr := bitRank_prev_self hk v hb2 hb
      exact ⟨hpr.1, by rw [hbsing]; exact hpr.2⟩
    have hw_mem : bitV Φ k v b_i hb ∈ qbfPref Φ k (bitV Φ k v (b_i - 1) (by omega)) :=
      qbfPref_symm Φ hk _ _ hu_w.1
    by_cases hne : b_i - 1 = a_i
    · -- `b_i - 1 = a_i` only happens in `cOnly` for `r0` / `r1`
      unfold BitOpenOrder at hord; dsimp only at hord
      rcases hmode with hm | hm
      · rw [hm] at hord
        cases hk_kind : req.pid.kind <;> rw [hk_kind] at hord <;> simp [portTvNat] at hord
        · omega
        · omega
        · omega
        · have : a_i = bitLen Φ v - 1 := hord.2.1; omega
      · rw [hm] at hord hbody
        rcases hbody.1 with ⟨f, hf, htu_c⟩
        cases hk_kind : req.pid.kind <;> rw [hk_kind] at hord hf htu_c <;> dsimp only at hord
        · -- r0
          obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v false req.pid.slot hf
          have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
          have htv_eq : portTv Φ k v .r0 req.pid.slot = bitV Φ k v b_i hb := by
            have : portTvNat (numReads Φ v) .r0 req.pid.slot % bitLen Φ v = b_i := by
              rw [Nat.mod_eq_of_lt (by simp [portTvNat]; omega)]; exact hord.2.1.symm
            exact bitV_congr this
          have htu_eq : portTu Φ k v .r0 req.pid.slot = bitV Φ k v (b_i - 1) (by omega) := by
            have : portTuNat .r0 req.pid.slot % bitLen Φ v = b_i - 1 := by
              rw [Nat.mod_eq_of_lt (by simp [portTuNat]; omega), hne]; exact hord.1.symm
            exact bitV_congr this
          have hr := (port_bit_ranks hk hf false rfl).2.2.2.2
          rw [htv_eq, htu_eq] at hr; rw [htu_eq] at htu_c
          exact not_stable_of_swants hstab hu_w ⟨hw_mem, by rw [htu_c]; exact hr⟩
        · -- r1
          obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v true req.pid.slot hf
          have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
          have htv_eq : portTv Φ k v .r1 req.pid.slot = bitV Φ k v b_i hb := by
            have : portTvNat (numReads Φ v) .r1 req.pid.slot % bitLen Φ v = b_i := by
              rw [Nat.mod_eq_of_lt (by simp [portTvNat]; omega)]; exact hord.2.1.symm
            exact bitV_congr this
          have htu_eq : portTu Φ k v .r1 req.pid.slot = bitV Φ k v (b_i - 1) (by omega) := by
            have : portTuNat .r1 req.pid.slot % bitLen Φ v = b_i - 1 := by
              rw [Nat.mod_eq_of_lt (by simp [portTuNat]; omega), hne]; exact hord.1.symm
            exact bitV_congr this
          have hr := (port_bit_ranks hk hf true rfl).2.2.2.2
          rw [htv_eq, htu_eq] at hr; rw [htu_eq] at htu_c
          exact not_stable_of_swants hstab hu_w ⟨hw_mem, by rw [htu_c]; exact hr⟩
        · simp [portTuNat] at hord; omega
        · simp [portTuNat] at hord; omega
    · -- `b_i - 1 ≠ a_i`: cascade partner is `b_i - 2`
      have hmate := bitSplitMate_pred_of_lt hLeven hsplit.1 hsplit.2.1 hsplit.2.2.1 hb2 hne
      have hw_mu : μ.val (bitV Φ k v (b_i - 1) (by omega)) = bitV Φ k v (b_i - 2) (by omega) := by
        have hm := hsplit.2.2.2 ⟨b_i - 1, by omega⟩ (by dsimp; exact hne) (by dsimp; omega)
        simpa [bitV, hmate] using hm
      have hnp := bitRank_next_vs_prev hk v (i := b_i - 1) (by omega) (by omega)
      have hsub1 : b_i - 1 + 1 = b_i := by omega
      have hsub2 : b_i - 1 - 1 = b_i - 2 := by omega
      have hw_u : SWants Φ hk μ (bitV Φ k v (b_i - 1) (by omega)) (bitV Φ k v b_i hb) := by
        refine ⟨hw_mem, ?_⟩
        rw [hw_mu]
        have he1 : bitV Φ k v (b_i - 1 + 1) (by omega) = bitV Φ k v b_i hb := bitV_congr hsub1
        have he2 : bitV Φ k v (b_i - 1 - 1) (by omega) = bitV Φ k v (b_i - 2) (by omega) := bitV_congr hsub2
        rw [he1, he2] at hnp; exact hnp
      exact not_stable_of_swants hstab hu_w hw_u
  · by_cases hb1 : b_i = 1
    · -- Case `b_i = 1`: `(bitV v 1, f01.c_)` blocks
      obtain ⟨g, hg⟩ := findPort_compileProg_flip_isSome Φ v .f01 (Or.inl rfl)
      have hok : req.mode = .inOnly ∨ req.pid ≠ ⟨v, .f01, 0⟩ := by
        rcases hmode with hm | hm
        · exact Or.inl hm
        · right; intro hpid
          unfold BitOpenOrder at hord; dsimp only at hord; rw [hm] at hord
          have hk_eq : req.pid.kind = .f01 := congrArg PortId.kind hpid
          rw [hk_eq] at hord; omega
      have hch := hc_eq_h .f01 0 g hg hok
      have htu_eq : portTu Φ k v .f01 0 = bitV Φ k v b_i hb := by
        have : portTuNat .f01 0 % bitLen Φ v = b_i := by
          simp only [portTuNat]; rw [hb1, Nat.mod_eq_of_lt (by omega)]
        exact bitV_congr this
      have hbr := (port_bit_ranks hk hg false (by simp [portBitOk])).2.2.1
      rw [htu_eq] at hbr
      have hu_w : SWants Φ hk μ (bitV Φ k v b_i hb) (.inl (.mod (g .c_))) :=
        ⟨hbr.1, by rw [hbsing]; exact hbr.2⟩
      obtain ⟨pc, pr, hpref⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hw_u : SWants Φ hk μ (.inl (.mod (g .c_))) (bitV Φ k v b_i hb) :=
        swants_of_gap hk (by
          rw [hpref .c_, hch, htu_eq]
          change _ = [] ++ bitV Φ k v b_i hb :: padBlock Φ k 0 ++ .inl (.mod (g .h)) :: padBlock Φ k 1
          simp [portPref, List.append_assoc]) (by simp [padBlock_length]; omega)
      exact not_stable_of_swants hstab hu_w hw_u
    · -- Case `b_i = 0`
      have hb0 : b_i = 0 := by omega
      by_cases ha1 : a_i = 1
      · -- `a_i = 1, b_i = 0`: `cOnly` + `f01`, `(bitV v 0, bitV v 1)` blocks
        unfold BitOpenOrder at hord; dsimp only at hord
        have hcm : req.mode = .cOnly := by
          rcases hmode with hm | hm
          · rw [hm] at hord
            cases hk_kind : req.pid.kind <;> rw [hk_kind] at hord <;> simp [portTvNat] at hord
            · omega
            · omega
            · omega
            · have : a_i = bitLen Φ v - 1 := hord.2.1; omega
          · exact hm
        rw [hcm] at hord hbody
        have hk_f01 : req.pid.kind = .f01 := by
          cases hk_kind : req.pid.kind <;> rw [hk_kind] at hord <;> simp [portTvNat, portTuNat] at hord <;> omega
        rcases hbody.1 with ⟨f, hf, htu_c⟩
        rw [hk_f01] at hf htu_c
        have hsl : req.pid.slot = 0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) req.pid.slot hf
        rw [hsl] at hf htu_c
        have htv_eq : portTv Φ k v .f01 0 = bitV Φ k v b_i hb := by
          have : portTvNat (numReads Φ v) .f01 0 % bitLen Φ v = b_i := by
            simp only [portTvNat]; rw [hb0, Nat.mod_eq_of_lt (by omega)]
          exact bitV_congr this
        have htu_eq : portTu Φ k v .f01 0 = bitV Φ k v 1 (by omega) := by
          have : portTuNat .f01 0 % bitLen Φ v = 1 := by
            simp only [portTuNat]; rw [Nat.mod_eq_of_lt (by omega)]
          exact bitV_congr this
        have hpr := port_bit_ranks hk hf false (by simp [portBitOk])
        have hu_w : SWants Φ hk μ (bitV Φ k v b_i hb) (bitV Φ k v 1 (by omega)) := by
          have h1 := hpr.2.2.2.1; rw [htv_eq, htu_eq] at h1
          exact ⟨h1.1, by rw [hbsing]; exact h1.2⟩
        have hw_u : SWants Φ hk μ (bitV Φ k v 1 (by omega)) (bitV Φ k v b_i hb) := by
          have h2 := hpr.2.2.2.2; rw [htv_eq, htu_eq] at h2; rw [htu_eq] at htu_c
          exact ⟨qbfPref_symm Φ hk _ _ hu_w.1, by rw [htu_c]; exact h2⟩
        exact not_stable_of_swants hstab hu_w hw_u
      · -- `a_i ≠ 1, b_i = 0`: `(bitV v 0, f10.c_)` blocks
        obtain ⟨g, hg⟩ := findPort_compileProg_flip_isSome Φ v .f10 (Or.inr rfl)
        have hok : req.mode = .inOnly ∨ req.pid ≠ ⟨v, .f10, 0⟩ := by
          rcases hmode with hm | hm
          · exact Or.inl hm
          · right; intro hpid
            unfold BitOpenOrder at hord; dsimp only at hord; rw [hm] at hord
            have hk_eq : req.pid.kind = .f10 := congrArg PortId.kind hpid
            rw [hk_eq] at hord; omega
        have hch := hc_eq_h .f10 0 g hg hok
        have htu_eq : portTu Φ k v .f10 0 = bitV Φ k v b_i hb := by
          have : portTuNat .f10 0 % bitLen Φ v = b_i := by
            simp only [portTuNat]; rw [hb0, Nat.mod_eq_of_lt (by omega)]
          exact bitV_congr this
        have hbr := (port_bit_ranks hk hg true (by simp [portBitOk])).2.2.1
        rw [htu_eq] at hbr
        have hu_w : SWants Φ hk μ (bitV Φ k v b_i hb) (.inl (.mod (g .c_))) :=
          ⟨hbr.1, by rw [hbsing]; exact hbr.2⟩
        obtain ⟨pc, pr, hpref⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
        have hw_u : SWants Φ hk μ (.inl (.mod (g .c_))) (bitV Φ k v b_i hb) :=
          swants_of_gap hk (by
            rw [hpref .c_, hch, htu_eq]
            change _ = [] ++ bitV Φ k v b_i hb :: padBlock Φ k 0 ++ .inl (.mod (g .h)) :: padBlock Φ k 1
            simp [portPref, List.append_assoc]) (by simp [padBlock_length]; omega)
        exact not_stable_of_swants hstab hu_w hw_u

theorem modQuiet_ent_wants_caller {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {a : Fin Φ.qprefix.length → Bool}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hctx : ModCtx Φ k M caller ret lift)
    (hq : ModQuietDiv Φ k M lift none a τ μ) :
    SWants Φ hk μ (lift (ModV.ent M)) caller := by
  cases M with
  | noop =>
    dsimp only [ModV.ent]
    exact swants_of_gap hk (by
      rw [hctx.pref NoopV.ent, hq]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift NoopV.out :: padBlock Φ k 1
      simp [modPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  | fail =>
    dsimp only [ModV.ent]
    exact swants_of_gap hk (by
      rw [hctx.pref FailV.ent, hq.1]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift FailV.inp :: padBlock Φ k 1
      simp [modPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  | port v kind slot =>
    dsimp only [ModV.ent]
    rw [ModQuietDiv, PortQuietDiv, if_neg (by simp)] at hq
    exact swants_of_gap hk (by
      rw [hctx.pref PortV.ent, hq PortV.ent]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift PortV.s :: (padBlock Φ k 1 ++ [lift PortV.d] ++ padBlock Φ k 2)
      simp [modPref, portPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  | seq2 m0 m1 =>
    dsimp only [ModV.ent]
    exact swants_of_gap hk (by
      rw [hctx.pref (.inl SeqV.ent), hq.1]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift (.inl SeqV.p0) :: padBlock Φ k 1
      simp [modPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  | choice m0 m1 =>
    dsimp only [ModV.ent]
    exact swants_of_gap hk (by
      rw [hctx.pref (.inl ChoiceV.ent), hq.1]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift (.inl ChoiceV.inp) :: padBlock Φ k 1
      simp [modPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  | forallVar v s0 s1 body =>
    dsimp only [ModV.ent]
    exact swants_of_gap hk (by
      rw [hctx.pref (.inl ForallV.ent), hq.2.1]
      change _ = [] ++ caller :: padBlock Φ k 0 ++ lift (.inl (ForallV.p 0)) :: padBlock Φ k 1
      simp [modPref, List.append_assoc]) (by simp [padBlock_length]; omega)

theorem portActive_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpref : ∀ pv, qbfPref Φ k (lift pv) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift pv)
    (hret : μ.val (lift .out) = lift .out → SWants Φ hk μ ret (lift .out))
    (hpa : PortActive Φ k v kind slot caller lift div a_in a br τ μ)
    (hroot : RootInv Φ k a br div τ μ) (hbit : BitInv Φ k a br div τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  rcases hpa with ⟨_, ⟨_, _, _, _, hout, _, _, _, _, _, _⟩ | ⟨_, pk, hgeom, _, hbr, _⟩⟩
  · refine not_stable_of_swants hstab (u := lift .out) (v := ret) ?_ (hret hout)
    exact swants_of_single hk hout
      (by rw [hpref .out]; change _ = (lift .d :: padBlock Φ k 0) ++ ret :: padBlock Φ k 1; simp [portPref, List.append_assoc])
      (by simp [padBlock_length]; omega)
  · cases pk with
    | inBit =>
      subst hbr
      exact bitInv_split_not_stable hk hroot hbit (Or.inl rfl) hstab
    | cBit =>
      subst hbr
      exact bitInv_split_not_stable hk hroot hbit (Or.inr rfl) hstab
    | _ => exact portCoreGeom_not_stable hk hpref hgeom ⟨by decide, by decide⟩ hstab

theorem portUnwind_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpref : ∀ pv, qbfPref Φ k (lift pv) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift pv)
    (hpu : PortUnwind Φ k v kind slot ret lift div a_in a br τ μ)
    (hroot : RootInv Φ k a br div τ μ) (hbit : BitInv Φ k a br div τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  rcases hpu with ⟨_, hout, ⟨_, _, _, hent, hde, _, _, _, _, _⟩ | ⟨_, _, _, hd, _, _, _, _, _, _⟩ | ⟨_, pk, hgeom, hbr, _⟩⟩
  · refine not_stable_of_swants hstab (u := lift .ent) (v := lift .d) ?_ ?_
    · exact swants_of_single hk hent
        (by rw [hpref .ent]; change _ = ([caller] ++ padBlock Φ k 0 ++ [lift .s] ++ padBlock Φ k 1) ++ lift .d :: padBlock Φ k 2; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .d, hde]; change _ = [] ++ lift .ent :: padBlock Φ k 0 ++ lift .e :: (padBlock Φ k 1 ++ [lift .out] ++ padBlock Φ k 2); simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · refine not_stable_of_swants hstab (u := lift .d) (v := lift .out) ?_ ?_
    · exact swants_of_single hk hd
        (by rw [hpref .d]; change _ = ([lift .ent] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1) ++ lift .out :: padBlock Φ k 2; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hpref .out, hout]; change _ = [] ++ lift .d :: padBlock Φ k 0 ++ ret :: padBlock Φ k 1; simp [portPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  · cases pk with
    | inBit => subst hbr; exact bitInv_split_not_stable hk hroot hbit (Or.inl rfl) hstab
    | cBit => subst hbr; exact bitInv_split_not_stable hk hroot hbit (Or.inr rfl) hstab
    | _ => exact portCoreGeom_not_stable hk hpref hgeom ⟨by decide, by decide⟩ hstab

theorem modUnwind_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hctx : ModCtx Φ k M caller ret lift)
    (hu : ModUnwind Φ k M ret lift div a_in a br τ μ)
    (hroot : RootInv Φ k a br div τ μ) (hbit : BitInv Φ k a br div τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  cases M with
  | noop =>
    rcases hu with ⟨_, _, _, _, hent, hout⟩
    refine not_stable_of_swants hstab (u := lift NoopV.ent) (v := lift NoopV.out) ?_ ?_
    · exact swants_of_single hk hent
        (by rw [hctx.pref NoopV.ent]; change _ = (caller :: padBlock Φ k 0) ++ lift NoopV.out :: padBlock Φ k 1; simp [modPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · exact swants_of_gap hk
        (by rw [hctx.pref NoopV.out, hout]; change _ = [] ++ lift NoopV.ent :: padBlock Φ k 0 ++ ret :: padBlock Φ k 1; simp [modPref, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | fail => exact hu.elim
  | port v kind slot => exact portUnwind_not_stable hk hctx.pref hu hroot hbit hstab
  | seq2 m0 m1 =>
    rcases hu with ⟨_, _, _, hp2, _, _, (⟨_, hent, hm0, _⟩ | ⟨_, hm0, _, hm1⟩ | ⟨_, hm1, _, _⟩)⟩
    · refine not_stable_of_swants hstab (u := lift (.inl .ent)) (v := lift (.inl .p0)) ?_ ?_
      · exact swants_of_single hk hent
          (by rw [hctx.pref (.inl .ent)]; change _ = (caller :: padBlock Φ k 0) ++ lift (.inl .p0) :: padBlock Φ k 1; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .p0), match_symm hm0]; change _ = [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++ lift (.inl .m0) :: (padBlock Φ k 1 ++ [lift (.inr (.inl (ModV.ent m0)))] ++ padBlock Φ k 2); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl .m0)) (v := lift (.inl .p1)) ?_ ?_
      · exact swants_of_single hk hm0
          (by rw [hctx.pref (.inl .m0)]; change _ = [] ++ lift (.inl .p1) :: (lift (.inl .p0) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .p1), match_symm hm1]; change _ = ([lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0) ++ lift (.inl .m0) :: padBlock Φ k 1 ++ lift (.inl .m1) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (ModV.ent m1)))] ++ padBlock Φ k 3); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl .m1)) (v := lift (.inl .p2)) ?_ ?_
      · exact swants_of_single hk hm1
          (by rw [hctx.pref (.inl .m1)]; change _ = [] ++ lift (.inl .p2) :: (lift (.inl .p1) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .p2), hp2]; change _ = ([lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++ lift (.inl .m1) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
  | choice m0 m1 =>
    rcases hu with ⟨_, _, _, hout, _, _, (⟨_, hent, hinp⟩ | ⟨_, hm, _⟩)⟩
    · refine not_stable_of_swants hstab (u := lift (.inl .ent)) (v := lift (.inl .inp)) ?_ ?_
      · exact swants_of_single hk hent
          (by rw [hctx.pref (.inl .ent)]; change _ = (caller :: padBlock Φ k 0) ++ lift (.inl .inp) :: padBlock Φ k 1; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .inp), hinp]; change _ = [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++ lift (.inl .m) :: (padBlock Φ k 1 ++ [lift (.inr (.inl (ModV.ent m0))), lift (.inr (.inr (ModV.ent m1)))] ++ padBlock Φ k 2); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl .m)) (v := lift (.inl .out)) ?_ ?_
      · exact swants_of_single hk hm
          (by rw [hctx.pref (.inl .m)]; change _ = [] ++ lift (.inl .out) :: (lift (.inl .inp) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .out), hout]; change _ = ([lift (.inr (.inl (ModV.out m0))), lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0) ++ lift (.inl .m) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
  | forallVar v s0 s1 body =>
    rcases hu with ⟨_, _, _, _, hp4, _, _, _, _, _, _, (⟨_, hent, hm0, _, _, _⟩ | ⟨_, hm0, _, hm1, _, _⟩ | ⟨_, hm1, _, _, hm2, _⟩ | ⟨_, hm2, _, _, _, hm3⟩ | ⟨_, hm3, _, _, _, _⟩)⟩
    · refine not_stable_of_swants hstab (u := lift (.inl .ent)) (v := lift (.inl (.p 0))) ?_ ?_
      · exact swants_of_single hk hent
          (by rw [hctx.pref (.inl .ent)]; change _ = (caller :: padBlock Φ k 0) ++ lift (.inl (.p 0)) :: padBlock Φ k 1; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl (.p 0)), match_symm hm0]; change _ = [] ++ lift (.inl .ent) :: padBlock Φ k 0 ++ lift (.inl (.m 0)) :: (padBlock Φ k 1 ++ [lift (.inl .de)] ++ padBlock Φ k 2); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl (.m 0))) (v := lift (.inl (.p 1))) ?_ ?_
      · exact swants_of_single hk hm0
          (by rw [hctx.pref (.inl (.m 0))]; change _ = [] ++ lift (.inl (.p 1)) :: (lift (.inl (.p 0)) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl (.p 1)), match_symm hm1]; change _ = ([lift (.inl .o0)] ++ padBlock Φ k 0) ++ lift (.inl (.m 0)) :: padBlock Φ k 1 ++ lift (.inl (.m 1)) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (2, .ent)))] ++ padBlock Φ k 3); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl (.m 1))) (v := lift (.inl (.p 2))) ?_ ?_
      · exact swants_of_single hk hm1
          (by rw [hctx.pref (.inl (.m 1))]; change _ = [] ++ lift (.inl (.p 2)) :: (lift (.inl (.p 1)) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl (.p 2)), match_symm hm2]; change _ = ([lift (.inr (.inr (2, .out)))] ++ padBlock Φ k 0) ++ lift (.inl (.m 1)) :: padBlock Φ k 1 ++ lift (.inl (.m 2)) :: (padBlock Φ k 2 ++ [lift (.inl .de)] ++ padBlock Φ k 3); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl (.m 2))) (v := lift (.inl (.p 3))) ?_ ?_
      · exact swants_of_single hk hm2
          (by rw [hctx.pref (.inl (.m 2))]; change _ = [] ++ lift (.inl (.p 3)) :: (lift (.inl (.p 2)) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl (.p 3)), match_symm hm3]; change _ = ([lift (.inl .o1)] ++ padBlock Φ k 0) ++ lift (.inl (.m 2)) :: padBlock Φ k 1 ++ lift (.inl (.m 3)) :: (padBlock Φ k 2 ++ [lift (.inr (.inr (3, .ent)))] ++ padBlock Φ k 3); simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := lift (.inl (.m 3))) (v := lift (.inl (.p 4))) ?_ ?_
      · exact swants_of_single hk hm3
          (by rw [hctx.pref (.inl (.m 3))]; change _ = [] ++ lift (.inl (.p 4)) :: (lift (.inl (.p 3)) :: padBlock Φ k 0); simp [modPref])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl (.p 4)), hp4]; change _ = ([lift (.inr (.inr (3, .out)))] ++ padBlock Φ k 0) ++ lift (.inl (.m 3)) :: padBlock Φ k 1 ++ ret :: padBlock Φ k 2; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)

theorem forallDispStage_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    {div : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)} {bodyActive : Prop}
    (hctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hs : ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo
            im io kmain kother smain sother div a_stage a br τ μ bodyActive)
    (hba : bodyActive →
      (μ.val (lift (.inr (.inl (ModV.out body)))) = lift (.inr (.inl (ModV.out body))) →
        SWants Φ hk μ (lift (.inl .be)) (lift (.inr (.inl (ModV.out body))))) → False)
    (hmap : (val = false ∧ pc = .p 0 ∧ mc = .m 0 ∧ pr = .p 1 ∧ mbm = .mb0 ∧ om = .o0 ∧
             mbo = .mb1 ∧ oo = .o1 ∧ im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ smain = s0 ∧
             kother = .r1 ∧ sother = s1) ∨
            (val = true ∧ pc = .p 2 ∧ mc = .m 2 ∧ pr = .p 3 ∧ mbm = .mb1 ∧ om = .o1 ∧
             mbo = .mb0 ∧ oo = .o0 ∧ im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ smain = s1 ∧
             kother = .r0 ∧ sother = s0))
    (hroot : RootInv Φ k a br div τ μ) (hbit : BitInv Φ k a br div τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  let L (f : ForallV) := lift (.inl f)
  let B := fun z => lift (.inr (.inl z))
  let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
  have hP0_pref : ∀ pv, qbfPref Φ k (P 0 pv) =
      portPref Φ k (L .be) (L .o0) (portTv Φ k v .r0 s0) (portTu Φ k v .r0 s0) (P 0) pv :=
    fun pv => hctx.pref (.inr (.inr (0, pv)))
  have hP1_pref : ∀ pv, qbfPref Φ k (P 1 pv) =
      portPref Φ k (L .be) (L .o1) (portTv Φ k v .r1 s1) (portTu Φ k v .r1 s1) (P 1) pv :=
    fun pv => hctx.pref (.inr (.inr (1, pv)))
  have hbe_wants_bo : μ.val (L .be) = L .mbt → SWants Φ hk μ (L .be) (B (ModV.out body)) := fun h =>
    swants_of_gap hk (by
      rw [hctx.pref (.inl .be), h]
      change _ = [] ++ B (ModV.out body) :: padBlock Φ k 0 ++ L .mbt ::
        (padBlock Φ k 1 ++ [L .mb0, L .mb1] ++ padBlock Φ k 2 ++ [P 0 .ent, P 1 .ent] ++ padBlock Φ k 3)
      simp [modPref, L, B, P, List.append_assoc]) (by simp [padBlock_length]; omega)
  have ho0_wants_p0 : μ.val (L .o0) = L .mb0 → SWants Φ hk μ (L .o0) (P 0 .out) := fun h =>
    swants_of_gap hk (by
      rw [hctx.pref (.inl .o0), h]
      change _ = [] ++ P 0 .out :: padBlock Φ k 0 ++ L .mb0 :: (padBlock Φ k 1 ++ [L (.p 1)] ++ padBlock Φ k 2)
      simp [modPref, L, P, List.append_assoc]) (by simp [padBlock_length]; omega)
  have ho1_wants_p1 : μ.val (L .o1) = L .mb1 → SWants Φ hk μ (L .o1) (P 1 .out) := fun h =>
    swants_of_gap hk (by
      rw [hctx.pref (.inl .o1), h]
      change _ = [] ++ P 1 .out :: padBlock Φ k 0 ++ L .mb1 :: (padBlock Φ k 1 ++ [L (.p 3)] ++ padBlock Φ k 2)
      simp [modPref, L, P, List.append_assoc]) (by simp [padBlock_length]; omega)
  have hP0_rest_ent : PortQuietDiv Φ k v .r0 s0 (P 0) none τ μ → SWants Φ hk μ (P 0 .ent) (L .be) := fun hq => by
    rw [PortQuietDiv, if_neg (by simp)] at hq
    exact swants_of_gap hk (by
      rw [hP0_pref .ent, hq .ent]
      change _ = [] ++ L .be :: padBlock Φ k 0 ++ P 0 .s :: (padBlock Φ k 1 ++ [P 0 .d] ++ padBlock Φ k 2)
      simp [portPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  have hP1_rest_ent : PortQuietDiv Φ k v .r1 s1 (P 1) none τ μ → SWants Φ hk μ (P 1 .ent) (L .be) := fun hq => by
    rw [PortQuietDiv, if_neg (by simp)] at hq
    exact swants_of_gap hk (by
      rw [hP1_pref .ent, hq .ent]
      change _ = [] ++ L .be :: padBlock Φ k 0 ++ P 1 .s :: (padBlock Φ k 1 ++ [P 1 .d] ++ padBlock Φ k 2)
      simp [portPref, List.append_assoc]) (by simp [padBlock_length]; omega)
  rcases hs with ⟨_, _, _, hmain | hfin⟩
  · rcases hmain with ⟨hmc, hde, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10⟩
    · rcases h1 with ⟨_, _, _, _, hdi, _, _, _, hqb, _⟩
      refine not_stable_of_swants hstab (u := L .di) (v := B (ModV.ent body)) ?_
        (modQuiet_ent_wants_caller hk body (modCtx_forall_body hctx) hqb)
      exact swants_of_single hk hdi
        (by rw [hctx.pref (.inl .di)]; change _ = ([L .de] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1) ++ B (ModV.ent body) :: padBlock Φ k 2; simp [modPref, L, B, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · rcases h2 with ⟨_, hmbt, _, _, _, _, hact⟩
      exact hba hact (fun _ => hbe_wants_bo (match_symm hmbt))
    · rcases h3 with ⟨_, _, _, hmbt, hdi, _, _, _, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .mbt) (v := L .di) ?_ ?_
      · exact swants_of_single hk hmbt
          (by rw [hctx.pref (.inl .mbt)]; change _ = [L .be] ++ L .di :: padBlock Φ k 0; simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .di), hdi]; change _ = ([L .de] ++ padBlock Φ k 0) ++ L .mbt :: padBlock Φ k 1 ++ B (ModV.ent body) :: padBlock Φ k 2; simp [modPref, L, B, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · rcases h4 with ⟨_, _, _, _, hunw, _, _⟩
      exact modUnwind_not_stable hk body (modCtx_forall_body hctx) hunw hroot hbit hstab
    · rcases h5 with ⟨_, _, _, hbe, _, _, _, _, _, hq0, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .be) (v := P 0 .ent) ?_ (hP0_rest_ent hq0)
      exact swants_of_single hk hbe
        (by rw [hctx.pref (.inl .be)]; change _ = ([B (ModV.out body)] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0, L .mb1] ++ padBlock Φ k 2) ++ P 0 .ent :: (P 1 .ent :: padBlock Φ k 3); simp [modPref, L, B, P, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · rcases h6 with ⟨_, _, hmb0, hmb1, _, _, _, hpa⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact portActive_not_stable hk hP0_pref (fun _ => ho0_wants_p0 (match_symm hmb0)) hpa hroot hbit hstab
      · exact portActive_not_stable hk hP1_pref (fun _ => ho1_wants_p1 (match_symm hmb1)) hpa hroot hbit hstab
    · rcases h7 with ⟨_, _, hmb0, hmb1, _, _, _, hpa⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact portActive_not_stable hk hP1_pref (fun _ => ho1_wants_p1 (match_symm hmb1)) hpa hroot hbit hstab
      · exact portActive_not_stable hk hP0_pref (fun _ => ho0_wants_p0 (match_symm hmb0)) hpa hroot hbit hstab
    · rcases h8 with ⟨_, _, _, hmbm, _, hbe, _, _, _, _, _, _⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine not_stable_of_swants hstab (u := L .mb0) (v := L .be) ?_ ?_
        · exact swants_of_single hk hmbm
            (by rw [hctx.pref (.inl .mb0)]; change _ = [L .o0] ++ L .be :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .be), hbe]; change _ = ([B (ModV.out body)] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1) ++ L .mb0 :: (L .mb1 :: padBlock Φ k 2) ++ P 0 .ent :: (P 1 .ent :: padBlock Φ k 3); simp [modPref, L, B, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · refine not_stable_of_swants hstab (u := L .mb1) (v := L .be) ?_ ?_
        · exact swants_of_single hk hmbm
            (by rw [hctx.pref (.inl .mb1)]; change _ = [L .o1] ++ L .be :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .be), hbe]; change _ = ([B (ModV.out body)] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0]) ++ L .mb1 :: (padBlock Φ k 2 ++ [P 0 .ent]) ++ P 1 .ent :: padBlock Φ k 3; simp [modPref, L, B, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
    · rcases h9 with ⟨_, _, _, _, _, hpu, _, _⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact portUnwind_not_stable hk hP0_pref hpu hroot hbit hstab
      · exact portUnwind_not_stable hk hP1_pref hpu hroot hbit hstab
    · rcases h10 with ⟨_, _, _, hom, _, _, _, _, _⟩
      rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine not_stable_of_swants hstab (u := L .o0) (v := L (.p 1)) ?_ ?_
        · exact swants_of_single hk hom
            (by rw [hctx.pref (.inl .o0)]; change _ = ([P 0 .out] ++ padBlock Φ k 0 ++ [L .mb0] ++ padBlock Φ k 1) ++ L (.p 1) :: padBlock Φ k 2; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 1)), match_symm hmc]; change _ = [] ++ L .o0 :: padBlock Φ k 0 ++ L (.m 0) :: (padBlock Φ k 1 ++ [L (.m 1)] ++ padBlock Φ k 2 ++ [P 2 .ent] ++ padBlock Φ k 3); simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · refine not_stable_of_swants hstab (u := L .o1) (v := L (.p 3)) ?_ ?_
        · exact swants_of_single hk hom
            (by rw [hctx.pref (.inl .o1)]; change _ = ([P 1 .out] ++ padBlock Φ k 0 ++ [L .mb1] ++ padBlock Φ k 1) ++ L (.p 3) :: padBlock Φ k 2; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 3)), match_symm hmc]; change _ = [] ++ L .o1 :: padBlock Φ k 0 ++ L (.m 2) :: (padBlock Φ k 1 ++ [L (.m 3)] ++ padBlock Φ k 2 ++ [P 3 .ent] ++ padBlock Φ k 3); simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
  · rcases hfin with ⟨_, _, _, hom, _, _, (⟨_, hmc, hde, _, _⟩ | ⟨_, hde, _, hdi, _⟩ | ⟨_, hmbt, _, _, hbe⟩ | ⟨_, hmbm, _, _, _⟩)⟩
    · rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine not_stable_of_swants hstab (u := L (.m 0)) (v := L (.p 0)) ?_ ?_
        · exact swants_of_single hk hmc
            (by rw [hctx.pref (.inl (.m 0))]; change _ = [L (.p 1)] ++ L (.p 0) :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 0)), match_symm hde]; change _ = ([L .ent] ++ padBlock Φ k 0) ++ L (.m 0) :: padBlock Φ k 1 ++ L .de :: padBlock Φ k 2; simp [modPref, L, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · refine not_stable_of_swants hstab (u := L (.m 2)) (v := L (.p 2)) ?_ ?_
        · exact swants_of_single hk hmc
            (by rw [hctx.pref (.inl (.m 2))]; change _ = [L (.p 3)] ++ L (.p 2) :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 2)), match_symm hde]; change _ = ([P 2 .out] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1) ++ L (.m 2) :: padBlock Φ k 2 ++ L .de :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := L .de) (v := L .di) ?_ ?_
      · exact swants_of_single hk hde
          (by rw [hctx.pref (.inl .de)]; change _ = ([L (.p 0), L (.p 2)] ++ padBlock Φ k 0) ++ L .di :: padBlock Φ k 1; simp [modPref, L, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .di), hdi]; change _ = [] ++ L .de :: padBlock Φ k 0 ++ L .mbt :: (padBlock Φ k 1 ++ [B (ModV.ent body)] ++ padBlock Φ k 2); simp [modPref, L, B, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · refine not_stable_of_swants hstab (u := L .mbt) (v := L .be) ?_ ?_
      · exact swants_of_single hk hmbt
          (by rw [hctx.pref (.inl .mbt)]; change _ = [] ++ L .be :: (L .di :: padBlock Φ k 0); simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .be), hbe]; change _ = ([B (ModV.out body)] ++ padBlock Φ k 0) ++ L .mbt :: padBlock Φ k 1 ++ L .mb0 :: (L .mb1 :: padBlock Φ k 2 ++ [P 0 .ent, P 1 .ent] ++ padBlock Φ k 3); simp [modPref, L, B, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .be), hbe]; change _ = ([B (ModV.out body)] ++ padBlock Φ k 0) ++ L .mbt :: (padBlock Φ k 1 ++ [L .mb0]) ++ L .mb1 :: (padBlock Φ k 2 ++ [P 0 .ent, P 1 .ent] ++ padBlock Φ k 3); simp [modPref, L, B, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
    · rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine not_stable_of_swants hstab (u := L .mb0) (v := L .o0) ?_ ?_
        · exact swants_of_single hk hmbm
            (by rw [hctx.pref (.inl .mb0)]; change _ = [] ++ L .o0 :: (L .be :: padBlock Φ k 0); simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .o0), hom]; change _ = ([P 0 .out] ++ padBlock Φ k 0) ++ L .mb0 :: padBlock Φ k 1 ++ L (.p 1) :: padBlock Φ k 2; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · refine not_stable_of_swants hstab (u := L .mb1) (v := L .o1) ?_ ?_
        · exact swants_of_single hk hmbm
            (by rw [hctx.pref (.inl .mb1)]; change _ = [] ++ L .o1 :: (L .be :: padBlock Φ k 0); simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .o1), hom]; change _ = ([P 1 .out] ++ padBlock Φ k 0) ++ L .mb1 :: padBlock Φ k 1 ++ L (.p 3) :: padBlock Φ k 2; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)

theorem modActive_not_stable {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hctx : ModCtx Φ k M caller ret lift)
    (hret : μ.val (lift (ModV.out M)) = lift (ModV.out M) → SWants Φ hk μ ret (lift (ModV.out M)))
    (ha : ModActive Φ k M caller ret lift div a_in a br τ μ)
    (hroot : RootInv Φ k a br div τ μ) (hbit : BitInv Φ k a br div τ μ)
    (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) : False := by
  induction M generalizing caller ret a_in a with
  | noop =>
    rcases ha with ⟨_, _, _, _, _, hout⟩
    refine not_stable_of_swants hstab (u := lift NoopV.out) (v := ret) ?_ (hret hout)
    exact swants_of_single hk hout
      (by rw [hctx.pref NoopV.out]; change _ = (lift NoopV.ent :: padBlock Φ k 0) ++ ret :: padBlock Φ k 1; simp [modPref, List.append_assoc])
      (by simp [padBlock_length]; omega)
  | fail =>
    rcases ha with ⟨_, _, _, _, (⟨_, hinp, hsink⟩ | hcyc)⟩
    · refine not_stable_of_swants hstab (u := lift FailV.inp) (v := lift (FailV.sink .d)) ?_ ?_
      · exact swants_of_single hk hinp
          (by rw [hctx.pref FailV.inp]; change _ = (lift FailV.ent :: padBlock Φ k 0) ++ lift (FailV.sink .d) :: padBlock Φ k 1; simp [modPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (FailV.sink .d), hsink.1]; change _ = [] ++ lift FailV.inp :: padBlock Φ k 0 ++ lift (FailV.sink .a) :: padBlock Φ k 1; simp [modPref, sinkPref, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · exact sinkCyc_not_stable hk (fun s => hctx.pref (FailV.sink s)) hcyc hstab
  | port v kind slot =>
    exact portActive_not_stable hk hctx.pref hret ha hroot hbit hstab
  | seq2 m0 m1 ih0 ih1 =>
    let L (s : SeqV) := lift (.inl s)
    let L0 := fun z => lift (.inr (.inl z))
    let L1 := fun z => lift (.inr (.inr z))
    rcases ha with ⟨_, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9⟩
    · rcases h1 with ⟨_, _, _, _, hp0, _, _, hq0, _⟩
      refine not_stable_of_swants hstab (u := L .p0) (v := L0 (ModV.ent m0)) ?_
        (modQuiet_ent_wants_caller hk m0 (modCtx_seq0 hctx) hq0)
      exact swants_of_single hk hp0
        (by rw [hctx.pref (.inl .p0)]; change _ = ([L .ent] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1) ++ L0 (ModV.ent m0) :: padBlock Φ k 2; simp [modPref, L, L0, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · rcases h2 with ⟨_, hm0, _, ha0, _⟩
      exact ih0 (modCtx_seq0 hctx) (fun _ => swants_of_gap hk (by
        rw [hctx.pref (.inl .p1), match_symm hm0]
        change _ = [] ++ L0 (ModV.out m0) :: padBlock Φ k 0 ++ L .m0 :: (padBlock Φ k 1 ++ [L .m1] ++ padBlock Φ k 2 ++ [L1 (ModV.ent m1)] ++ padBlock Φ k 3)
        simp [modPref, L, L0, L1, List.append_assoc]) (by simp [padBlock_length]; omega)) ha0 hroot hbit
    · rcases h3 with ⟨_, _, _, hm0, hp0, _, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .m0) (v := L .p0) ?_ ?_
      · exact swants_of_single hk hm0
          (by rw [hctx.pref (.inl .m0)]; change _ = [L .p1] ++ L .p0 :: padBlock Φ k 0; simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .p0), hp0]; change _ = ([L .ent] ++ padBlock Φ k 0) ++ L .m0 :: padBlock Φ k 1 ++ L0 (ModV.ent m0) :: padBlock Φ k 2; simp [modPref, L, L0, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · exact modUnwind_not_stable hk m0 (modCtx_seq0 hctx) h4.2.2.2.1 hroot hbit hstab
    · rcases h5 with ⟨_, _, _, _, hp1, _, _, _, hq1⟩
      refine not_stable_of_swants hstab (u := L .p1) (v := L1 (ModV.ent m1)) ?_
        (modQuiet_ent_wants_caller hk m1 (modCtx_seq1 hctx) hq1)
      exact swants_of_single hk hp1
        (by rw [hctx.pref (.inl .p1)]; change _ = ([L0 (ModV.out m0)] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1 ++ [L .m1] ++ padBlock Φ k 2) ++ L1 (ModV.ent m1) :: padBlock Φ k 3; simp [modPref, L, L0, L1, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · rcases h6 with ⟨_, _, hm1, _, _, _, ha1⟩
      exact ih1 (modCtx_seq1 hctx) (fun _ => swants_of_gap hk (by
        rw [hctx.pref (.inl .p2), match_symm hm1]
        change _ = [] ++ L1 (ModV.out m1) :: padBlock Φ k 0 ++ L .m1 :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        simp [modPref, L, L1, List.append_assoc]) (by simp [padBlock_length]; omega)) ha1 hroot hbit
    · rcases h7 with ⟨_, _, _, hm1, _, hp1, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .m1) (v := L .p1) ?_ ?_
      · exact swants_of_single hk hm1
          (by rw [hctx.pref (.inl .m1)]; change _ = [L .p2] ++ L .p1 :: padBlock Φ k 0; simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .p1), hp1]; change _ = ([L0 (ModV.out m0)] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1) ++ L .m1 :: padBlock Φ k 2 ++ L1 (ModV.ent m1) :: padBlock Φ k 3; simp [modPref, L, L0, L1, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · rcases h8 with ⟨_, _, _, _, _, _, hu1⟩
      exact modUnwind_not_stable hk m1 (modCtx_seq1 hctx) hu1 hroot hbit hstab
    · rcases h9 with ⟨_, _, _, _, hp2, _, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .p2) (v := ret) ?_ (hret hp2)
      exact swants_of_single hk hp2
        (by rw [hctx.pref (.inl .p2)]; change _ = ([L1 (ModV.out m1)] ++ padBlock Φ k 0 ++ [L .m1] ++ padBlock Φ k 1) ++ ret :: padBlock Φ k 2; simp [modPref, L, L1, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | choice m0 m1 ih0 ih1 =>
    let L (c : ChoiceV) := lift (.inl c)
    let L0 := fun z => lift (.inr (.inl z))
    let L1 := fun z => lift (.inr (.inr z))
    rcases ha with ⟨_, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8⟩
    · rcases h1 with ⟨_, _, _, _, hinp, _, hq0, _⟩
      refine not_stable_of_swants hstab (u := L .inp) (v := L0 (ModV.ent m0)) ?_
        (modQuiet_ent_wants_caller hk m0 (modCtx_choice0 hctx) hq0)
      exact swants_of_single hk hinp
        (by rw [hctx.pref (.inl .inp)]; change _ = ([L .ent] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1) ++ L0 (ModV.ent m0) :: (L1 (ModV.ent m1) :: padBlock Φ k 2); simp [modPref, L, L0, L1, List.append_assoc])
        (by simp [padBlock_length]; omega)
    · rcases h2 with ⟨_, hm, ha0, _⟩
      exact ih0 (modCtx_choice0 hctx) (fun _ => swants_of_gap hk (by
        rw [hctx.pref (.inl .out), match_symm hm]
        change _ = [] ++ L0 (ModV.out m0) :: (L1 (ModV.out m1) :: padBlock Φ k 0) ++ L .m :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        simp [modPref, L, L0, L1, List.append_assoc]) (by simp [padBlock_length]; omega)) ha0 hroot hbit
    · rcases h3 with ⟨_, _, _, hm, hinp, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .m) (v := L .inp) ?_ ?_
      · exact swants_of_single hk hm
          (by rw [hctx.pref (.inl .m)]; change _ = [L .out] ++ L .inp :: padBlock Φ k 0; simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .inp), hinp]; change _ = ([L .ent] ++ padBlock Φ k 0) ++ L .m :: padBlock Φ k 1 ++ L0 (ModV.ent m0) :: (L1 (ModV.ent m1) :: padBlock Φ k 2); simp [modPref, L, L0, L1, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · exact modUnwind_not_stable hk m0 (modCtx_choice0 hctx) h4.2.2.1 hroot hbit hstab
    · rcases h5 with ⟨_, hm, ha1, _⟩
      exact ih1 (modCtx_choice1 hctx) (fun _ => swants_of_gap hk (by
        rw [hctx.pref (.inl .out), match_symm hm]
        change _ = [L0 (ModV.out m0)] ++ L1 (ModV.out m1) :: padBlock Φ k 0 ++ L .m :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        simp [modPref, L, L0, L1, List.append_assoc]) (by simp [padBlock_length]; omega)) ha1 hroot hbit
    · rcases h6 with ⟨_, _, _, hm, hinp, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .m) (v := L .inp) ?_ ?_
      · exact swants_of_single hk hm
          (by rw [hctx.pref (.inl .m)]; change _ = [L .out] ++ L .inp :: padBlock Φ k 0; simp [modPref, L])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .inp), hinp]; change _ = ([L .ent] ++ padBlock Φ k 0) ++ L .m :: (padBlock Φ k 1 ++ [L0 (ModV.ent m0)]) ++ L1 (ModV.ent m1) :: padBlock Φ k 2; simp [modPref, L, L0, L1, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · exact modUnwind_not_stable hk m1 (modCtx_choice1 hctx) h7.2.2.1 hroot hbit hstab
    · rcases h8 with ⟨_, _, _, _, hout, _, _, _⟩
      refine not_stable_of_swants hstab (u := L .out) (v := ret) ?_ (hret hout)
      exact swants_of_single hk hout
        (by rw [hctx.pref (.inl .out)]; change _ = ([L0 (ModV.out m0), L1 (ModV.out m1)] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1) ++ ret :: padBlock Φ k 2; simp [modPref, L, L0, L1, List.append_assoc])
        (by simp [padBlock_length]; omega)
  | forallVar v s0 s1 body ih =>
    let L (f : ForallV) := lift (.inl f)
    let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
    have hP2_pref : ∀ pv, qbfPref Φ k (P 2 pv) =
        portPref Φ k (L (.p 1)) (L (.p 2)) (portTv Φ k v .f01 0) (portTu Φ k v .f01 0) (P 2) pv :=
      fun pv => hctx.pref (.inr (.inr (2, pv)))
    have hP3_pref : ∀ pv, qbfPref Φ k (P 3 pv) =
        portPref Φ k (L (.p 3)) (L (.p 4)) (portTv Φ k v .f10 0) (portTu Φ k v .f10 0) (P 3) pv :=
      fun pv => hctx.pref (.inr (.inr (3, pv)))
    rcases ha with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩
    · rcases h1 with ⟨_, _, _, _, hp0, hdisp, _, _, _, _, _⟩
      refine not_stable_of_swants hstab (u := L (.p 0)) (v := L .de) ?_ ?_
      · exact swants_of_single hk hp0
          (by rw [hctx.pref (.inl (.p 0))]; change _ = ([L .ent] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1) ++ L .de :: padBlock Φ k 2; simp [modPref, L, List.append_assoc])
          (by simp [padBlock_length]; omega)
      · exact swants_of_gap hk
          (by rw [hctx.pref (.inl .de), hdisp.1]; change _ = [] ++ L (.p 0) :: (L (.p 2) :: padBlock Φ k 0) ++ L .di :: padBlock Φ k 1; simp [modPref, L, List.append_assoc])
          (by simp [padBlock_length]; omega)
    · rcases h2 with ⟨_, _, _, hs⟩
      exact forallDispStage_not_stable hk hctx hs (fun hba hbe => ih (modCtx_forall_body hctx) hbe hba hroot hbit)
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hroot hbit hstab
    · rcases h3 with ⟨hdisp, _, _, _, a1, _, _, h3a | h3b | h3c | h3d | h3e⟩
      · rcases h3a with ⟨_, _, _, _, hp1, _, _, _, _, hq2, _⟩
        rw [PortQuietDiv, if_neg (by simp)] at hq2
        refine not_stable_of_swants hstab (u := L (.p 1)) (v := P 2 .ent) ?_ ?_
        · exact swants_of_single hk hp1
            (by rw [hctx.pref (.inl (.p 1))]; change _ = ([L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1 ++ [L (.m 1)] ++ padBlock Φ k 2) ++ P 2 .ent :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hP2_pref .ent, hq2 .ent]; change _ = [] ++ L (.p 1) :: padBlock Φ k 0 ++ P 2 .s :: (padBlock Φ k 1 ++ [P 2 .d] ++ padBlock Φ k 2); simp [portPref, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · rcases h3b with ⟨_, hm1, _, _, _, _, hpa⟩
        exact portActive_not_stable hk hP2_pref (fun _ => swants_of_gap hk (by
          rw [hctx.pref (.inl (.p 2)), match_symm hm1]
          change _ = [] ++ P 2 .out :: padBlock Φ k 0 ++ L (.m 1) :: (padBlock Φ k 1 ++ [L (.m 2)] ++ padBlock Φ k 2 ++ [L .de] ++ padBlock Φ k 3)
          simp [modPref, L, P, List.append_assoc]) (by simp [padBlock_length]; omega)) hpa hroot hbit hstab
      · rcases h3c with ⟨_, _, _, hm1, hp1, _, _, _, _, _, _⟩
        refine not_stable_of_swants hstab (u := L (.m 1)) (v := L (.p 1)) ?_ ?_
        · exact swants_of_single hk hm1
            (by rw [hctx.pref (.inl (.m 1))]; change _ = [L (.p 2)] ++ L (.p 1) :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 1)), hp1]; change _ = ([L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1) ++ L (.m 1) :: padBlock Φ k 2 ++ P 2 .ent :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · rcases h3d with ⟨_, _, _, _, _, _, hpu⟩
        exact portUnwind_not_stable hk hP2_pref hpu hroot hbit hstab
      · rcases h3e with ⟨_, _, _, _, hp2, _, _⟩
        refine not_stable_of_swants hstab (u := L (.p 2)) (v := L .de) ?_ ?_
        · exact swants_of_single hk hp2
            (by rw [hctx.pref (.inl (.p 2))]; change _ = ([P 2 .out] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1 ++ [L (.m 2)] ++ padBlock Φ k 2) ++ L .de :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl .de), hdisp.1]; change _ = [L (.p 0)] ++ L (.p 2) :: padBlock Φ k 0 ++ L .di :: padBlock Φ k 1; simp [modPref, L, List.append_assoc])
            (by simp [padBlock_length]; omega)
    · rcases h4 with ⟨_, _, _, a1, _, _, hs⟩
      exact forallDispStage_not_stable hk hctx hs (fun hba hbe => ih (modCtx_forall_body hctx) hbe hba hroot hbit)
        (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hroot hbit hstab
    · rcases h5 with ⟨_, _, _, _, a1, a3, _, _, _, _, h5a | h5b | h5c | h5d | h5e⟩
      · rcases h5a with ⟨_, _, _, _, hp3, _, _, _, _, _, hq3⟩
        rw [PortQuietDiv, if_neg (by simp)] at hq3
        refine not_stable_of_swants hstab (u := L (.p 3)) (v := P 3 .ent) ?_ ?_
        · exact swants_of_single hk hp3
            (by rw [hctx.pref (.inl (.p 3))]; change _ = ([L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1 ++ [L (.m 3)] ++ padBlock Φ k 2) ++ P 3 .ent :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hP3_pref .ent, hq3 .ent]; change _ = [] ++ L (.p 3) :: padBlock Φ k 0 ++ P 3 .s :: (padBlock Φ k 1 ++ [P 3 .d] ++ padBlock Φ k 2); simp [portPref, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · rcases h5b with ⟨_, hm3, _, _, _, _, hpa⟩
        exact portActive_not_stable hk hP3_pref (fun _ => swants_of_gap hk (by
          rw [hctx.pref (.inl (.p 4)), match_symm hm3]
          change _ = [] ++ P 3 .out :: padBlock Φ k 0 ++ L (.m 3) :: (padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
          simp [modPref, L, P, List.append_assoc]) (by simp [padBlock_length]; omega)) hpa hroot hbit hstab
      · rcases h5c with ⟨_, _, _, hm3, hp3, _, _, _, _, _, _⟩
        refine not_stable_of_swants hstab (u := L (.m 3)) (v := L (.p 3)) ?_ ?_
        · exact swants_of_single hk hm3
            (by rw [hctx.pref (.inl (.m 3))]; change _ = [L (.p 4)] ++ L (.p 3) :: padBlock Φ k 0; simp [modPref, L])
            (by simp [padBlock_length]; omega)
        · exact swants_of_gap hk
            (by rw [hctx.pref (.inl (.p 3)), hp3]; change _ = ([L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1) ++ L (.m 3) :: padBlock Φ k 2 ++ P 3 .ent :: padBlock Φ k 3; simp [modPref, L, P, List.append_assoc])
            (by simp [padBlock_length]; omega)
      · rcases h5d with ⟨_, _, _, _, _, _, hpu⟩
        exact portUnwind_not_stable hk hP3_pref hpu hroot hbit hstab
      · rcases h5e with ⟨_, _, _, _, hp4, _, _⟩
        refine not_stable_of_swants hstab (u := L (.p 4)) (v := ret) ?_ (hret hp4)
        exact swants_of_single hk hp4
          (by rw [hctx.pref (.inl (.p 4))]; change _ = ([P 3 .out] ++ padBlock Φ k 0 ++ [L (.m 3)] ++ padBlock Φ k 1) ++ ret :: padBlock Φ k 2; simp [modPref, L, P, List.append_assoc])
          (by simp [padBlock_length]; omega)

theorem inv_stable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) (hstab : IsKStable (qbfGraph Φ hk) (qbfRank Φ hk) k μ) :
    ∃ a0 a : Fin Φ.qprefix.length → Bool, ModSound (compileProg Φ) a0 a := by
  rcases hinv with ⟨a, br, div, τ, _, hroot, hbit⟩
  have hroot' := hroot
  rcases hroot' with h1 | h2 | h3 | h4 | h5 | h6
  · rcases h1 with ⟨_, _, _, hsrc, _, _, hq⟩
    have hwant1 : SWants Φ hk μ (.inl (.root .src)) (.inl (.mod (ModV.ent (compileProg Φ)))) :=
      swants_of_single hk hsrc (by
        change rootPref Φ k .src = (.inl (.root .mr) :: padBlock Φ k 0) ++
          .inl (.mod (ModV.ent (compileProg Φ))) :: padBlock Φ k 1
        simp [rootPref, List.append_assoc]) (by simp [padBlock_length]; omega)
    have hwant2 := modQuiet_ent_wants_caller hk (compileProg Φ) (modCtx_top Φ k) hq
    exact (not_stable_of_swants hstab hwant1 hwant2).elim
  · rcases h2.2.2.2.2.2.2.2 with ⟨a0, hms⟩
    exact ⟨a0, a, hms⟩
  · rcases h3.2.2.2.2.2.2.2 with ⟨a0, hms⟩
    exact ⟨a0, a, hms⟩
  · rcases h4.2.2.2.2.2.2.2 with ⟨a0, hret⟩
    exact ⟨a0, a, modReturned_modSound (compileProg Φ) hret⟩
  · rcases h5 with ⟨_, hmr, _, a0, hact⟩
    have hrr : μ.val (.inl (.root .rr)) = .inl (.root .mr) := match_symm hmr
    have hret : μ.val (.inl (.mod (ModV.out (compileProg Φ)))) = .inl (.mod (ModV.out (compileProg Φ))) →
        SWants Φ hk μ (.inl (.root .rr)) (.inl (.mod (ModV.out (compileProg Φ)))) := fun _ =>
      swants_of_gap hk (by
        rw [hrr]
        change rootPref Φ k .rr = [] ++ .inl (.mod (ModV.out (compileProg Φ))) :: padBlock Φ k 0 ++
          .inl (.root .mr) :: (padBlock Φ k 1 ++ [.inl (.root .fin)] ++ padBlock Φ k 2)
        simp [rootPref, List.append_assoc]) (by simp [padBlock_length]; omega)
    exact (modActive_not_stable hk (compileProg Φ) (modCtx_top Φ k) hret hact hroot hbit hstab).elim
  · rcases h6.2.2.2 with ⟨a0, hunw⟩
    exact ⟨a0, a, modUnwind_modSound (compileProg Φ) hunw⟩

-- Section 8: No Double-Divorce Blocking Pairs (`inv_no_double_divorce`)

theorem not_swants_pad {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ) (p : PadV k) (v : QBFV Φ k) :
    ¬ SWants Φ hk μ (.inr p) v := by
  rintro ⟨_, hgap⟩
  rw [hpad p, qbfRank_pad_mate hk p] at hgap
  simp only [qbfRank] at hgap
  omega

theorem matching_core_not_pad {Φ : QBF} {k : ℕ} {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ) (u : CoreV Φ) (p : PadV k) :
    μ.val (.inl u) ≠ .inr p := by
  intro heq
  have hsym := match_symm heq
  rw [hpad p] at hsym
  cases hsym

theorem not_swants_of_near_end {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    {u : CoreV Φ} {v : QBFV Φ k} {l1 opt pads : List (QBFV Φ k)}
    (hu_ne : μ.val (.inl u) ≠ .inl u)
    (heq : qbfPref Φ k (.inl u) = l1 ++ v :: opt ++ pads)
    (hopt : opt.length ≤ 1)
    (hpads : ∀ y ∈ pads, ∃ p : PadV k, y = .inr p) :
    ¬ SWants Φ hk μ (.inl u) v := by
  rintro ⟨_, hgap⟩
  have hmem : μ.val (.inl u) ∈ qbfPref Φ k (.inl u) := (hacc (.inl u)).resolve_left hu_ne
  rw [heq] at hmem
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with (h1 | rfl | h2) | h3
  · obtain ⟨s1, s2, hs⟩ := List.append_of_mem h1
    subst hs
    have heq' : qbfPref Φ k (.inl u) = s1 ++ μ.val (.inl u) :: s2 ++ v :: (opt ++ pads) := by
      simpa [List.append_assoc] using heq
    exact qbfRank_not_gap_rev hk heq' hgap
  · omega
  · cases opt with
    | nil => cases h2
    | cons w rest =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at h2; subst h2
        have heq' : qbfPref Φ k (.inl u) = l1 ++ v :: [] ++ μ.val (.inl u) :: pads := by
          simpa [List.append_assoc] using heq
        exact qbfRank_not_gap_pair hk heq' (by simp; omega) hgap
      | cons _ _ => simp at hopt
  · obtain ⟨p, hp⟩ := hpads _ h3
    exact matching_core_not_pad hpad u p hp

theorem mem_padBlock_inr {Φ : QBF} {k : ℕ} (b : Fin 4) {y : QBFV Φ k}
    (hy : y ∈ padBlock Φ k b) : ∃ p : PadV k, y = .inr p := by
  simp only [padBlock, List.mem_map] at hy
  rcases hy with ⟨j, _, rfl⟩; exact ⟨(b, j), rfl⟩

theorem mem_padBlock0m1_inr {Φ : QBF} {k : ℕ} {y : QBFV Φ k}
    (hy : y ∈ padBlock0m1 Φ k) : ∃ p : PadV k, y = .inr p := by
  simp only [padBlock0m1, List.mem_map] at hy
  rcases hy with ⟨j, _, rfl⟩; exact ⟨(0, j), rfl⟩

theorem not_swants_of_mem_padBlock {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ) (b : Fin 4) {u v : QBFV Φ k}
    (hv : v ∈ padBlock Φ k b) : ¬ SWants Φ hk μ v u := by
  obtain ⟨p, rfl⟩ := mem_padBlock_inr b hv
  exact not_swants_pad hk hpad p u

theorem not_swants_of_mem_padBlock0m1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ) {u v : QBFV Φ k}
    (hv : v ∈ padBlock0m1 Φ k) : ¬ SWants Φ hk μ v u := by
  obtain ⟨p, rfl⟩ := mem_padBlock0m1_inr hv
  exact not_swants_pad hk hpad p u

theorem modOut_not_swants_ret {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    (hctx : ModCtx Φ k M caller ret lift)
    (hcore : ∀ u : ModV M, ∃ c : CoreV Φ, lift u = .inl c)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hne : μ.val (lift (ModV.out M)) ≠ lift (ModV.out M)) :
    ¬ SWants Φ hk μ (lift (ModV.out M)) ret := by
  obtain ⟨c, hc⟩ := hcore (ModV.out M)
  rw [hc] at hne ⊢
  cases M with
  | noop =>
    exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift NoopV.ent] ++ padBlock Φ k 0)
      (opt := []) (pads := padBlock Φ k 1) hne
      (by rw [← hc]; dsimp only [ModV.out]; rw [hctx.pref NoopV.out]; simp [modPref, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 1 h)
  | fail =>
    exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift FailV.om] ++ padBlock Φ k 0)
      (opt := []) (pads := padBlock Φ k 1) hne
      (by rw [← hc]; dsimp only [ModV.out]; rw [hctx.pref FailV.out]; simp [modPref, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 1 h)
  | port v kind slot =>
    exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift PortV.d] ++ padBlock Φ k 0)
      (opt := []) (pads := padBlock Φ k 1) hne
      (by rw [← hc]; dsimp only [ModV.out]; rw [hctx.pref PortV.out]; simp [modPref, portPref, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 1 h)
  | seq2 m0 m1 =>
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0 ++ [lift (.inl .m1)] ++ padBlock Φ k 1)
      (opt := []) (pads := padBlock Φ k 2) hne
      (by rw [← hc]; change qbfPref Φ k (lift (.inl .p2)) = _; rw [hctx.pref (.inl .p2)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append])
      (by simp) (fun _ h => mem_padBlock_inr 2 h)
  | choice m0 m1 =>
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift (.inr (.inl (ModV.out m0))), lift (.inr (.inr (ModV.out m1)))] ++ padBlock Φ k 0 ++ [lift (.inl .m)] ++ padBlock Φ k 1)
      (opt := []) (pads := padBlock Φ k 2) hne
      (by rw [← hc]; change qbfPref Φ k (lift (.inl .out)) = _; rw [hctx.pref (.inl .out)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append])
      (by simp) (fun _ h => mem_padBlock_inr 2 h)
  | forallVar v s0 s1 body =>
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift (.inr (.inr (3, .out)))] ++ padBlock Φ k 0 ++ [lift (.inl (.m 3))] ++ padBlock Φ k 1)
      (opt := []) (pads := padBlock Φ k 2) hne
      (by rw [← hc]; change qbfPref Φ k (lift (.inl (.p 4))) = _; rw [hctx.pref (.inl (.p 4))]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append])
      (by simp) (fun _ h => mem_padBlock_inr 2 h)

theorem sink_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {entry : QBFV Φ k}
    {lift : SinkV → QBFV Φ k}
    (hpref : ∀ s, qbfPref Φ k (lift s) = sinkPref Φ k entry lift s)
    (hcore : ∀ s, ∃ c : CoreV Φ, lift s = .inl c)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hentry : μ.val entry ≠ entry → ¬ SWants Φ hk μ entry (lift .d))
    (s : SinkV) {v : QBFV Φ k} (hsu : μ.val (lift s) ≠ lift s) (hv : μ.val v ≠ v)
    (h1 : SWants Φ hk μ (lift s) v) (h2 : SWants Φ hk μ v (lift s)) : False := by
  have hmem := h1.1
  rw [hpref s] at hmem
  cases s with
  | d =>
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact hentry hv h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · obtain ⟨c, hc⟩ := hcore .d; rw [hc] at hsu h1
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [entry] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hsu (by rw [← hc, hpref .d]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | a =>
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | rfl) | hp0) | rfl) | hp1
    · obtain ⟨c, hc⟩ := hcore .d; rw [hc] at hv h2
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [entry] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hv (by rw [← hc, hpref .d]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · obtain ⟨c, hc⟩ := hcore .c; rw [hc] at hv h2
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .b] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hv (by rw [← hc, hpref .c]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · obtain ⟨c, hc⟩ := hcore .a; rw [hc] at hsu h1
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .d, lift .c] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hsu (by rw [← hc, hpref .a]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | b =>
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · obtain ⟨c, hc⟩ := hcore .a; rw [hc] at hv h2
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .d, lift .c] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hv (by rw [← hc, hpref .a]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · obtain ⟨c, hc⟩ := hcore .b; rw [hc] at hsu h1
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .a] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hsu (by rw [← hc, hpref .b]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | c =>
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · obtain ⟨c, hc⟩ := hcore .b; rw [hc] at hv h2
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .a] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hv (by rw [← hc, hpref .b]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · obtain ⟨c, hc⟩ := hcore .c; rw [hc] at hsu h1
      exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [lift .b] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hsu (by rw [← hc, hpref .c]; simp [sinkPref, List.append_assoc])
        (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2

theorem bit_not_swants_prev {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (v : Fin Φ.qprefix.length) {i : ℕ} (hi2 : 2 ≤ i) (hi : i < bitLen Φ v)
    (hne : μ.val (bitV Φ k v i hi) ≠ bitV Φ k v i hi) :
    ¬ SWants Φ hk μ (bitV Φ k v i hi) (bitV Φ k v (i - 1) (by omega)) := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have h0 : ¬ i = 0 := by omega
  have h1 : ¬ i = 1 := by omega
  by_cases hlast : i = bitLen Φ v - 1
  · have hsub : bitLen Φ v - 2 = i - 1 := by omega
    refine not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
      (l1 := portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0)
      (opt := [bitV Φ k v 0 (by omega)]) (pads := padBlock Φ k 1) hne ?_
      (by simp) (fun _ h => mem_padBlock_inr 1 h)
    simp only [qbfPref, corePref]; unfold bitPref; dsimp only; rw [dif_neg h0, dif_neg h1, dif_pos hlast]
    simp [bitV, List.append_assoc, hsub]
  · have hpref : qbfPref Φ k (.inl (.bit ⟨v, ⟨i, hi⟩⟩)) = bitPref Φ k ⟨v, ⟨i, hi⟩⟩ := rfl
    unfold bitPref at hpref; dsimp only at hpref
    rw [dif_neg h0, dif_neg h1, dif_neg hlast] at hpref
    by_cases hge : 3 ≤ i
    · rw [dif_pos hge] at hpref
      by_cases hs : (i - 3) / 4 < numReads Φ v
      · rw [dif_pos hs] at hpref
        by_cases hc1 : (((bitReads Φ v)[(i - 3) / 4]'hs).pol = false ∧ (i - 3) % 4 = 0) ∨
            (((bitReads Φ v)[(i - 3) / 4]'hs).pol = true ∧ (i - 3) % 4 = 1)
        · rw [if_pos hc1] at hpref
          exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
            (l1 := [bitV Φ k v (i + 1) (by omega)] ++ padBlock Φ k 0)
            (opt := portVertList Φ k v (if ((bitReads Φ v)[(i - 3) / 4]'hs).pol = true then .r1 else .r0) ((i - 3) / 4) .c_)
            (pads := padBlock Φ k 1) hne (by simpa [bitV, List.append_assoc] using hpref)
            (portVertList_length_le Φ k v _ _ _) (fun _ h => mem_padBlock_inr 1 h)
        · rw [if_neg hc1] at hpref
          by_cases hc2 : (((bitReads Φ v)[(i - 3) / 4]'hs).pol = false ∧ (i - 3) % 4 = 1) ∨
              (((bitReads Φ v)[(i - 3) / 4]'hs).pol = true ∧ (i - 3) % 4 = 2)
          · rw [if_pos hc2] at hpref
            exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
              (l1 := [bitV Φ k v (i + 1) (by omega)] ++ padBlock Φ k 0 ++
                portVertList Φ k v (if ((bitReads Φ v)[(i - 3) / 4]'hs).pol = true then .r1 else .r0) ((i - 3) / 4) .inp ++
                padBlock Φ k 1)
              (opt := []) (pads := padBlock Φ k 2) hne (by simpa [bitV, List.append_assoc] using hpref)
              (by simp) (fun _ h => mem_padBlock_inr 2 h)
          · rw [if_neg hc2] at hpref
            exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
              (l1 := [bitV Φ k v (i + 1) (by omega)] ++ padBlock Φ k 0)
              (opt := []) (pads := padBlock Φ k 1) hne (by simpa [bitV, List.append_assoc] using hpref)
              (by simp) (fun _ h => mem_padBlock_inr 1 h)
      · rw [dif_neg hs] at hpref
        exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
          (l1 := [bitV Φ k v (i + 1) (by omega)] ++ padBlock Φ k 0)
          (opt := []) (pads := padBlock Φ k 1) hne (by simpa [bitV, List.append_assoc] using hpref)
          (by simp) (fun _ h => mem_padBlock_inr 1 h)
    · rw [dif_neg hge] at hpref
      exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨i, hi⟩⟩)
        (l1 := [bitV Φ k v (i + 1) (by omega)] ++ padBlock Φ k 0)
        (opt := []) (pads := padBlock Φ k 1) hne (by simpa [bitV, List.append_assoc] using hpref)
        (by simp) (fun _ h => mem_padBlock_inr 1 h)

theorem portVertList_inp_not_swants {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ} {y : QBFV Φ k}
    (hy : y ∈ portVertList Φ k v kind s .inp) (hne : μ.val y ≠ y) :
    ¬ SWants Φ hk μ y (portTv Φ k v kind s) := by
  unfold portVertList at hy
  cases hf : findPort (compileProg Φ) v kind s with
  | none => simp [hf] at hy
  | some f =>
    simp only [hf, List.mem_singleton] at hy; subst hy
    obtain ⟨caller, ret, hpref⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
    exact not_swants_of_near_end hk hacc hpad (u := .mod (f .inp))
      (l1 := [.inl (.mod (f .x))] ++ padBlock Φ k 0)
      (opt := [.inl (.mod (f (.tin .d)))]) (pads := padBlock Φ k 1) hne
      (by rw [hpref .inp]; simp [portPref, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 1 h)

theorem bit_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (b : BitV Φ) {y : QBFV Φ k} (hb : μ.val (.inl (.bit b)) ≠ .inl (.bit b)) (hy : μ.val y ≠ y)
    (h1 : SWants Φ hk μ (.inl (.bit b)) y) (h2 : SWants Φ hk μ y (.inl (.bit b))) : False := by
  rcases b with ⟨v, ⟨idx, hlt⟩⟩
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hmem : y ∈ bitPref Φ k ⟨v, ⟨idx, hlt⟩⟩ := h1.1
  by_cases h0 : idx = 0
  · subst h0
    have hbp : qbfPref Φ k (.inl (.bit ⟨v, ⟨0, hlt⟩⟩)) =
        portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++
        padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2 := by
      simp only [qbfPref, corePref]; unfold bitPref; simp [bitV]
    rw [show bitPref Φ k ⟨v, ⟨0, hlt⟩⟩ = qbfPref Φ k (.inl (.bit ⟨v, ⟨0, hlt⟩⟩)) from rfl, hbp] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((hi | hp0) | rfl) | hp1) | rfl) | hc) | hp2
    · exact portVertList_inp_not_swants hk hacc hpad hi hy (by simpa [portTv, bitV] using h2)
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · refine not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)
        (l1 := portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 2) (by omega)])
        (opt := []) (pads := padBlock Φ k 1) hy ?_ (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
      simp only [qbfPref, corePref]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; simp [bitV, List.append_assoc]
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨0, hlt⟩⟩)
        (l1 := portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1)
        (opt := portVertList Φ k v .f10 0 .c_) (pads := padBlock Φ k 2) hb
        (by simpa [List.append_assoc] using hbp) (portVertList_length_le Φ k v .f10 0 .c_)
        (fun _ h => mem_padBlock_inr 2 h) h1
    · obtain ⟨s1, s2, hs⟩ := List.append_of_mem hc
      have hlen := portVertList_length_le Φ k v .f10 0 .c_
      rw [hs] at hlen; have hs2 : s2 = [] := by cases s2 with | nil => rfl | cons _ _ => simp at hlen; omega
      subst hs2
      exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨0, hlt⟩⟩)
        (l1 := portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++
          padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++ s1)
        (opt := []) (pads := padBlock Φ k 2) hb
        (by rw [hbp, hs]; simp [List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  · by_cases h1i : idx = 1
    · subst h1i
      have hbp : qbfPref Φ k (.inl (.bit ⟨v, ⟨1, hlt⟩⟩)) =
          [bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++
          padBlock Φ k 1 ++ portVertList Φ k v .f01 0 .c_ ++ padBlock Φ k 2 := by
        simp only [qbfPref, corePref]; unfold bitPref; simp [bitV]
      rw [show bitPref Φ k ⟨v, ⟨1, hlt⟩⟩ = qbfPref Φ k (.inl (.bit ⟨v, ⟨1, hlt⟩⟩)) from rfl, hbp] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((rfl | hp0) | rfl) | hp1) | hc) | hp2
      · exact bit_not_swants_prev hk hacc hpad v (by omega) (by omega) hy (by simpa [bitV] using h2)
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · refine not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨0, by omega⟩⟩)
          (l1 := portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1)
          (opt := portVertList Φ k v .f10 0 .c_) (pads := padBlock Φ k 2) hy ?_
          (portVertList_length_le Φ k v .f10 0 .c_) (fun _ h => mem_padBlock_inr 2 h) h2
        simp only [qbfPref, corePref]; unfold bitPref; simp [bitV, List.append_assoc]
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      · obtain ⟨s1, s2, hs⟩ := List.append_of_mem hc
        have hlen := portVertList_length_le Φ k v .f01 0 .c_
        rw [hs] at hlen; have hs2 : s2 = [] := by cases s2 with | nil => rfl | cons _ _ => simp at hlen; omega
        subst hs2
        exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨1, hlt⟩⟩)
          (l1 := [bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 ++ s1)
          (opt := []) (pads := padBlock Φ k 2) hb
          (by rw [hbp, hs]; simp [List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h) h1
      · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
    · by_cases hlast : idx = bitLen Φ v - 1
      · subst hlast
        have hbp : qbfPref Φ k (.inl (.bit ⟨v, ⟨bitLen Φ v - 1, hlt⟩⟩)) =
            portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 2) (by omega), bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 := by
          simp only [qbfPref, corePref]; unfold bitPref; dsimp only
          rw [dif_neg h0, dif_neg h1i, dif_pos rfl]
        rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨bitLen Φ v - 1, hlt⟩⟩)) from rfl, hbp] at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((hi | hp0) | (rfl | rfl)) | hp1
        · have htv : portTv Φ k v .f10 0 = .inl (.bit ⟨v, ⟨bitLen Φ v - 1, hlt⟩⟩) := by
            simp only [portTv]; congr 1; congr 1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only [portTvNat, bitLen]; rw [Nat.mod_eq_of_lt]; omega; omega)))
          exact portVertList_inp_not_swants hk hacc hpad hi hy (by rwa [htv])
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact bit_not_swants_prev hk hacc hpad v (by omega) hlt hb (by simpa [bitV] using h1)
        · exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨bitLen Φ v - 1, hlt⟩⟩)
            (l1 := portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 2) (by omega)])
            (opt := []) (pads := padBlock Φ k 1) hb
            (by simpa [List.append_assoc] using hbp) (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      · have hpref : qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) = bitPref Φ k ⟨v, ⟨idx, hlt⟩⟩ := rfl
        unfold bitPref at hpref; dsimp only at hpref
        rw [dif_neg h0, dif_neg h1i, dif_neg hlast] at hpref
        have hstep_nxt : y = bitV Φ k v (idx + 1) (by omega) → False := by
          rintro rfl
          exact bit_not_swants_prev hk hacc hpad v (by omega) (by omega) hy (by simpa [bitV] using h2)
        have hstep_prv : y = bitV Φ k v (idx - 1) (by omega) → False := by
          rintro rfl
          exact bit_not_swants_prev hk hacc hpad v (by omega) hlt hb (by simpa [bitV] using h1)
        by_cases hge : 3 ≤ idx
        · rw [dif_pos hge] at hpref
          by_cases hs : (idx - 3) / 4 < numReads Φ v
          · rw [dif_pos hs] at hpref
            by_cases hc1 : (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = false ∧ (idx - 3) % 4 = 0) ∨
                (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true ∧ (idx - 3) % 4 = 1)
            · rw [if_pos hc1] at hpref
              rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) from rfl, hpref] at hmem
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((rfl | hp0) | rfl) | hc) | hp1
              · exact hstep_nxt rfl
              · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
              · exact hstep_prv rfl
              · obtain ⟨s1, s2, hs'⟩ := List.append_of_mem hc
                have hlen := portVertList_length_le Φ k v (if ((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true then .r1 else .r0) ((idx - 3) / 4) .c_
                rw [hs'] at hlen; have hs2 : s2 = [] := by cases s2 with | nil => rfl | cons _ _ => simp at hlen; omega
                subst hs2
                exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨idx, hlt⟩⟩)
                  (l1 := [bitV Φ k v (idx + 1) (by omega)] ++ padBlock Φ k 0 ++ [bitV Φ k v (idx - 1) (by omega)] ++ s1)
                  (opt := []) (pads := padBlock Φ k 1) hb
                  (by rw [hpref, hs']; simp [bitV, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
              · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
            · rw [if_neg hc1] at hpref
              by_cases hc2 : (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = false ∧ (idx - 3) % 4 = 1) ∨
                  (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true ∧ (idx - 3) % 4 = 2)
              · rw [if_pos hc2] at hpref
                rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) from rfl, hpref] at hmem
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with ((((rfl | hp0) | hi) | hp1) | rfl) | hp2
                · exact hstep_nxt rfl
                · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
                · have htv : portTv Φ k v (if ((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true then .r1 else .r0) ((idx - 3) / 4) =
                      .inl (.bit ⟨v, ⟨idx, hlt⟩⟩) := by
                    rcases hc2 with ⟨hpol, hoff⟩ | ⟨hpol, hoff⟩
                    · simp only [portTv]; congr 1; congr 1
                      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [hpol, Bool.false_eq_true, ↓reduceIte, portTvNat]; rw [Nat.mod_eq_of_lt]; omega; omega)))
                    · simp only [portTv]; congr 1; congr 1
                      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [hpol, ↓reduceIte, portTvNat]; rw [Nat.mod_eq_of_lt]; omega; omega)))
                  exact portVertList_inp_not_swants hk hacc hpad hi hy (by rwa [htv])
                · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
                · exact hstep_prv rfl
                · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
              · rw [if_neg hc2] at hpref
                rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) from rfl, hpref] at hmem
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with ((rfl | hp0) | rfl) | hp1
                · exact hstep_nxt rfl
                · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
                · exact hstep_prv rfl
                · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · rw [dif_neg hs] at hpref
            rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) from rfl, hpref] at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with ((rfl | hp0) | rfl) | hp1
            · exact hstep_nxt rfl
            · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
            · exact hstep_prv rfl
            · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · rw [dif_neg hge] at hpref
          rw [show bitPref Φ k _ = qbfPref Φ k (.inl (.bit ⟨v, ⟨idx, hlt⟩⟩)) from rfl, hpref] at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((rfl | hp0) | rfl) | hp1
          · exact hstep_nxt rfl
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hstep_prv rfl
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2

theorem root_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (r : RootV) {y : QBFV Φ k} (hr : μ.val (.inl (.root r)) ≠ .inl (.root r)) (hy : μ.val y ≠ y)
    (h1 : SWants Φ hk μ (.inl (.root r)) y) (h2 : SWants Φ hk μ y (.inl (.root r))) : False := by
  have hmem : y ∈ rootPref Φ k r := h1.1
  have hmr_none : ∀ z, μ.val (.inl (.root .mr)) ≠ .inl (.root .mr) → SWants Φ hk μ (.inl (.root .mr)) z → SWants Φ hk μ z (.inl (.root .mr)) → False := by
    intro z hmr hz hz2
    have hzm : z ∈ rootPref Φ k .mr := hz.1
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzm
    rcases hzm with (rfl | rfl) | hp0
    · exact not_swants_of_near_end hk hacc hpad (u := .root .mr) (l1 := [])
        (opt := [.inl (.root .src)]) (pads := padBlock Φ k 0) hmr
        (by simp [qbfPref, corePref, rootPref]) (by simp) (fun _ h => mem_padBlock_inr 0 h) hz
    · exact not_swants_of_near_end hk hacc hpad (u := .root .mr) (l1 := [.inl (.root .rr)])
        (opt := []) (pads := padBlock Φ k 0) hmr
        (by simp [qbfPref, corePref, rootPref]) (by simp) (fun _ h => mem_padBlock_inr 0 h) hz
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 hz2
  cases r with
  | src =>
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact hmr_none _ hy h2 h1
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact not_swants_of_near_end hk hacc hpad (u := .root .src)
        (l1 := [.inl (.root .mr)] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hr
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | mr => exact hmr_none y hr h1 h2
  | rr =>
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
    · exact modOut_not_swants_ret hk (compileProg Φ) (modCtx_top Φ k) (fun w => ⟨.mod w, rfl⟩) hacc hpad hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hmr_none _ hy h2 h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · exact not_swants_of_near_end hk hacc hpad (u := .root .rr)
        (l1 := [.inl (.mod (ModV.out (compileProg Φ)))] ++ padBlock Φ k 0 ++ [.inl (.root .mr)] ++ padBlock Φ k 1)
        (opt := []) (pads := padBlock Φ k 2) hr
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  | fin =>
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact not_swants_of_near_end hk hacc hpad (u := .root .rr)
        (l1 := [.inl (.mod (ModV.out (compileProg Φ)))] ++ padBlock Φ k 0 ++ [.inl (.root .mr)] ++ padBlock Φ k 1)
        (opt := []) (pads := padBlock Φ k 2) hy
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h) h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact not_swants_of_near_end hk hacc hpad (u := .root .fin)
        (l1 := [.inl (.root .rr)] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hr
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h) h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | fin0 =>
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hp0
    · exact not_swants_of_near_end hk hacc hpad (u := .root .fin)
        (l1 := [.inl (.root .rr)] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hy
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2

theorem two_adj_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    {c : CoreV Φ} {a b y : QBFV Φ k}
    (heq : qbfPref Φ k (.inl c) = [a, b] ++ padBlock Φ k 0)
    (hc : μ.val (.inl c) ≠ .inl c)
    (h1 : SWants Φ hk μ (.inl c) y) (h2 : SWants Φ hk μ y (.inl c)) : False := by
  have hmem := h1.1
  rw [heq] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (rfl | rfl) | hp0
  · exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := []) (opt := [b]) (pads := padBlock Φ k 0)
      hc (by simpa using heq) (by simp) (fun _ h => mem_padBlock_inr 0 h) h1
  · exact not_swants_of_near_end hk hacc hpad (u := c) (l1 := [a]) (opt := []) (pads := padBlock Φ k 0)
      hc (by simpa using heq) (by simp) (fun _ h => mem_padBlock_inr 0 h) h1
  · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2

theorem port_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k}
    (hpref : ∀ u, qbfPref Φ k (lift u) = portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift u)
    (hcore : ∀ u, ∃ c : CoreV Φ, lift u = .inl c)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hcaller : μ.val caller ≠ caller → ¬ SWants Φ hk μ caller (lift .ent))
    (u : PortV) {y : QBFV Φ k} (hu : μ.val (lift u) ≠ lift u) (hy : μ.val y ≠ y)
    (h1 : SWants Φ hk μ (lift u) y) (h2 : SWants Φ hk μ y (lift u)) : False := by
  have hmem := h1.1
  rw [hpref u] at hmem
  have hent_d : μ.val (lift .ent) ≠ lift .ent → ¬ SWants Φ hk μ (lift .ent) (lift .d) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .ent; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [caller] ++ padBlock Φ k 0 ++ [lift .s] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2)
      hne (by rw [← hc, hpref .ent]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
  have hs_ent : μ.val (lift .s) ≠ lift .s → ¬ SWants Φ hk μ (lift .s) (lift .ent) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .s; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .q] ++ padBlock0m1 Φ k) (opt := [lift .x]) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .s]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hs_x : μ.val (lift .s) ≠ lift .s → ¬ SWants Φ hk μ (lift .s) (lift .x) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .s; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .q] ++ padBlock0m1 Φ k ++ [lift .ent]) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .s]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hx_inp : μ.val (lift .x) ≠ lift .x → ¬ SWants Φ hk μ (lift .x) (lift .inp) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .x; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .s] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .x]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hinp_tv : μ.val (lift .inp) ≠ lift .inp → ¬ SWants Φ hk μ (lift .inp) (portTv Φ k v kind slot) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .inp; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .x] ++ padBlock Φ k 0) (opt := [lift (.tin .d)]) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .inp]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hinp_tin : μ.val (lift .inp) ≠ lift .inp → ¬ SWants Φ hk μ (lift .inp) (lift (.tin .d)) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .inp; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .x] ++ padBlock Φ k 0 ++ [portTv Φ k v kind slot]) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .inp]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hh_e : μ.val (lift .h) ≠ lift .h → ¬ SWants Φ hk μ (lift .h) (lift .e) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .h; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .c_] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .h]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hc_h : μ.val (lift .c_) ≠ lift .c_ → ¬ SWants Φ hk μ (lift .c_) (lift .h) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .c_; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [portTu Φ k v kind slot] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .c_]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have he_q : μ.val (lift .e) ≠ lift .e → ¬ SWants Φ hk μ (lift .e) (lift .q) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .e; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .h] ++ padBlock Φ k 0) (opt := [lift .d]) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .e]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have he_d : μ.val (lift .e) ≠ lift .e → ¬ SWants Φ hk μ (lift .e) (lift .d) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .e; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .h] ++ padBlock Φ k 0 ++ [lift .q]) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .e]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hq_s : μ.val (lift .q) ≠ lift .q → ¬ SWants Φ hk μ (lift .q) (lift .s) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .q; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .e] ++ padBlock Φ k 0) (opt := [lift (.tq .d)]) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .q]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hq_tq : μ.val (lift .q) ≠ lift .q → ¬ SWants Φ hk μ (lift .q) (lift (.tq .d)) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .q; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .e] ++ padBlock Φ k 0 ++ [lift .s]) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .q]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  have hd_out : μ.val (lift .d) ≠ lift .d → ¬ SWants Φ hk μ (lift .d) (lift .out) := by
    intro hne; obtain ⟨c, hc⟩ := hcore .d; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .ent] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2)
      hne (by rw [← hc, hpref .d]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
  have hout_ret : μ.val (lift .out) ≠ lift .out → ¬ SWants Φ hk μ (lift .out) ret := by
    intro hne; obtain ⟨c, hc⟩ := hcore .out; rw [hc] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := c)
      (l1 := [lift .d] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1)
      hne (by rw [← hc, hpref .out]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
  cases u with
  | ent =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
    · exact hcaller hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hs_ent hy h2
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · exact hent_d hu h1
    · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  | s =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | (rfl | rfl)) | hp1
    · exact hq_s hy h2
    · exact not_swants_of_mem_padBlock0m1 hk hpad hp0 h2
    · exact hs_ent hu h1
    · exact hs_x hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | x =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact hs_x hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hx_inp hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | inp =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | (rfl | rfl)) | hp1
    · exact hx_inp hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hinp_tv hu h1
    · exact hinp_tin hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | h =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact hc_h hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hh_e hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | c_ =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact bit_no_double_divorce hk hacc hpad ⟨v, ⟨portTuNat kind slot % bitLen Φ v, Nat.mod_lt _ (by simp [bitLen])⟩⟩ hy hu h2 h1
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hc_h hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | e =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | (rfl | rfl)) | hp1
    · exact hh_e hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact he_q hu h1
    · exact he_d hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | q =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | (rfl | rfl)) | hp1
    · exact he_q hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hq_s hu h1
    · exact hq_tq hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | d =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
    · exact hent_d hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact he_d hy h2
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · exact hd_out hu h1
    · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  | out =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exact hd_out hy h2
    · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact hout_ret hu h1
    · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | tin s =>
    exact sink_no_double_divorce hk (fun w => by rw [hpref (.tin w)]; rfl) (fun w => hcore (.tin w)) hacc hpad hinp_tin s hu hy h1 h2
  | tq s =>
    exact sink_no_double_divorce hk (fun w => by rw [hpref (.tq w)]; rfl) (fun w => hcore (.tq w)) hacc hpad hq_tq s hu hy h1 h2

theorem mod_no_double_divorce {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    (hctx : ModCtx Φ k M caller ret lift)
    (hcore : ∀ u : ModV M, ∃ c : CoreV Φ, lift u = .inl c)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hcaller : μ.val caller ≠ caller → ¬ SWants Φ hk μ caller (lift (ModV.ent M)))
    (u : ModV M) {y : QBFV Φ k}
    (hu : μ.val (lift u) ≠ lift u) (hy : μ.val y ≠ y)
    (h1 : SWants Φ hk μ (lift u) y) (h2 : SWants Φ hk μ y (lift u)) : False := by
  induction M generalizing caller ret with
  | noop =>
    have hmem := h1.1; rw [hctx.pref u] at hmem
    have hent_out : μ.val (lift NoopV.ent) ≠ lift NoopV.ent → ¬ SWants Φ hk μ (lift NoopV.ent) (lift NoopV.out) := by
      intro hne; obtain ⟨c, hc⟩ := hcore NoopV.ent; rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [caller] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref NoopV.ent]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    cases u with
    | ent =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | hp0) | rfl) | hp1
      · exact hcaller hy h2
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exact hent_out hu h1
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    | out =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | hp0) | rfl) | hp1
      · exact hent_out hy h2
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exact modOut_not_swants_ret hk .noop hctx hcore hacc hpad hu h1
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | fail =>
    have hmem := h1.1; rw [hctx.pref u] at hmem
    have hent_inp : μ.val (lift FailV.ent) ≠ lift FailV.ent → ¬ SWants Φ hk μ (lift FailV.ent) (lift FailV.inp) := by
      intro hne; obtain ⟨c, hc⟩ := hcore FailV.ent; rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [caller] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref FailV.ent]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hinp_d : μ.val (lift FailV.inp) ≠ lift FailV.inp → ¬ SWants Φ hk μ (lift FailV.inp) (lift (FailV.sink .d)) := by
      intro hne; obtain ⟨c, hc⟩ := hcore FailV.inp; rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift FailV.ent] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref FailV.inp]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hom_out : μ.val (lift FailV.om) ≠ lift FailV.om → ¬ SWants Φ hk μ (lift FailV.om) (lift FailV.out) := by
      intro hne; obtain ⟨c, hc⟩ := hcore FailV.om; rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := []) (opt := []) (pads := padBlock Φ k 0) hne
        (by rw [← hc, hctx.pref FailV.om]; simp [modPref]) (by simp) (fun _ h => mem_padBlock_inr 0 h)
    cases u with
    | ent =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | hp0) | rfl) | hp1
      · exact hcaller hy h2
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exact hent_inp hu h1
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    | inp =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | hp0) | rfl) | hp1
      · exact hent_inp hy h2
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exact hinp_d hu h1
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    | om =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | hp0
      · exact hom_out hu h1
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    | out =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | hp0) | rfl) | hp1
      · exact hom_out hy h2
      · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exact modOut_not_swants_ret hk .fail hctx hcore hacc hpad hu h1
      · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    | sink s =>
      exact sink_no_double_divorce hk (fun w => by rw [hctx.pref (FailV.sink w)]; rfl) (fun w => hcore (FailV.sink w)) hacc hpad hinp_d s hu hy h1 h2
  | port v kind slot =>
    exact port_no_double_divorce hk v kind slot (fun w => by rw [hctx.pref w]; rfl) hcore hacc hpad hcaller u hu hy h1 h2
  | seq2 m0 m1 ih0 ih1 =>
    have hmem := h1.1; rw [hctx.pref u] at hmem
    have hent_p0 : μ.val (lift (.inl .ent)) ≠ lift (.inl .ent) → ¬ SWants Φ hk μ (lift (.inl .ent)) (lift (.inl .p0)) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .ent); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [caller] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref (.inl .ent)]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hp0_e0 : μ.val (lift (.inl .p0)) ≠ lift (.inl .p0) → ¬ SWants Φ hk μ (lift (.inl .p0)) (lift (.inr (.inl (ModV.ent m0)))) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .p0); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m0)] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .p0)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hp1_e1 : μ.val (lift (.inl .p1)) ≠ lift (.inl .p1) → ¬ SWants Φ hk μ (lift (.inl .p1)) (lift (.inr (.inr (ModV.ent m1)))) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .p1); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inr (.inl (ModV.out m0)))] ++ padBlock Φ k 0 ++ [lift (.inl .m0)] ++ padBlock Φ k 1 ++ [lift (.inl .m1)] ++ padBlock Φ k 2)
        (opt := []) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl .p1)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have hm0_none : ∀ z, μ.val (lift (.inl .m0)) ≠ lift (.inl .m0) → SWants Φ hk μ (lift (.inl .m0)) z → SWants Φ hk μ z (lift (.inl .m0)) → False := by
      intro z hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .m0); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .m0)]; rfl) hne hz1 hz2
    have hm1_none : ∀ z, μ.val (lift (.inl .m1)) ≠ lift (.inl .m1) → SWants Φ hk μ (lift (.inl .m1)) z → SWants Φ hk μ z (lift (.inl .m1)) → False := by
      intro z hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .m1); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .m1)]; rfl) hne hz1 hz2
    rcases u with s | (z | z)
    · cases s with
      | ent =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((rfl | hp0) | rfl) | hp1
        · exact hcaller hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hent_p0 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      | p0 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
        · exact hent_p0 hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hm0_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact hp0_e0 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
      | m0 => exact hm0_none y hu h1 h2
      | p1 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((((rfl | hp0) | rfl) | hp1) | rfl) | hp2) | rfl) | hp3
        · exact modOut_not_swants_ret hk m0 (modCtx_seq0 hctx) (fun w => hcore (.inr (.inl w))) hacc hpad hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hm0_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact hm1_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
        · exact hp1_e1 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2
      | m1 => exact hm1_none y hu h1 h2
      | p2 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
        · exact modOut_not_swants_ret hk m1 (modCtx_seq1 hctx) (fun w => hcore (.inr (.inr w))) hacc hpad hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hm1_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact modOut_not_swants_ret hk (.seq2 m0 m1) hctx hcore hacc hpad hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
    · exact ih0 (modCtx_seq0 hctx) (fun w => hcore (.inr (.inl w))) hp0_e0 z hu h1 h2
    · exact ih1 (modCtx_seq1 hctx) (fun w => hcore (.inr (.inr w))) hp1_e1 z hu h1 h2
  | choice m0 m1 ih0 ih1 =>
    have hmem := h1.1; rw [hctx.pref u] at hmem
    have hent_inp : μ.val (lift (.inl .ent)) ≠ lift (.inl .ent) → ¬ SWants Φ hk μ (lift (.inl .ent)) (lift (.inl .inp)) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .ent); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [caller] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref (.inl .ent)]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hinp_e0 : μ.val (lift (.inl .inp)) ≠ lift (.inl .inp) → ¬ SWants Φ hk μ (lift (.inl .inp)) (lift (.inr (.inl (ModV.ent m0)))) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .inp); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m)] ++ padBlock Φ k 1)
        (opt := [lift (.inr (.inr (ModV.ent m1)))]) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .inp)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hinp_e1 : μ.val (lift (.inl .inp)) ≠ lift (.inl .inp) → ¬ SWants Φ hk μ (lift (.inl .inp)) (lift (.inr (.inr (ModV.ent m1)))) := by
      intro hne; obtain ⟨c, hc⟩ := hcore (.inl .inp); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inl .ent)] ++ padBlock Φ k 0 ++ [lift (.inl .m)] ++ padBlock Φ k 1 ++ [lift (.inr (.inl (ModV.ent m0)))])
        (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .inp)]; simp only [modPref, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hm_none : ∀ z, μ.val (lift (.inl .m)) ≠ lift (.inl .m) → SWants Φ hk μ (lift (.inl .m)) z → SWants Φ hk μ z (lift (.inl .m)) → False := by
      intro z hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .m); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .m)]; rfl) hne hz1 hz2
    rcases u with c | (z | z)
    · cases c with
      | ent =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((rfl | hp0) | rfl) | hp1
        · exact hcaller hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hent_inp hu h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      | inp =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | (rfl | rfl)) | hp2
        · exact hent_inp hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hm_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact hinp_e0 hu h1
        · exact hinp_e1 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
      | m => exact hm_none y hu h1 h2
      | out =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((rfl | rfl) | hp0) | rfl) | hp1) | rfl) | hp2
        · exact modOut_not_swants_ret hk m0 (modCtx_choice0 hctx) (fun w => hcore (.inr (.inl w))) hacc hpad hy h2
        · exact modOut_not_swants_ret hk m1 (modCtx_choice1 hctx) (fun w => hcore (.inr (.inr w))) hacc hpad hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hm_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact modOut_not_swants_ret hk (.choice m0 m1) hctx hcore hacc hpad hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
    · exact ih0 (modCtx_choice0 hctx) (fun w => hcore (.inr (.inl w))) hinp_e0 z hu h1 h2
    · exact ih1 (modCtx_choice1 hctx) (fun w => hcore (.inr (.inr w))) hinp_e1 z hu h1 h2
  | forallVar v s0 s1 body ih =>
    have hmem := h1.1; rw [hctx.pref u] at hmem
    let L (f : ForallV) := lift (.inl f)
    let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
    have hent_p0 : μ.val (L .ent) ≠ L .ent → ¬ SWants Φ hk μ (L .ent) (L (.p 0)) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .ent); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [caller] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref (.inl .ent)]; simp [modPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hp0_de : μ.val (L (.p 0)) ≠ L (.p 0) → ¬ SWants Φ hk μ (L (.p 0)) (L .de) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl (.p 0)); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [L .ent] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl (.p 0))]; simp [modPref, L, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hp1_p2 : μ.val (L (.p 1)) ≠ L (.p 1) → ¬ SWants Φ hk μ (L (.p 1)) (P 2 .ent) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl (.p 1)); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1 ++ [L (.m 1)] ++ padBlock Φ k 2)
        (opt := []) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl (.p 1))]; simp [modPref, L, P, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have hp2_de : μ.val (L (.p 2)) ≠ L (.p 2) → ¬ SWants Φ hk μ (L (.p 2)) (L .de) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl (.p 2)); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [P 2 .out] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1 ++ [L (.m 2)] ++ padBlock Φ k 2)
        (opt := []) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl (.p 2))]; simp [modPref, L, P, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have hp3_p3 : μ.val (L (.p 3)) ≠ L (.p 3) → ¬ SWants Φ hk μ (L (.p 3)) (P 3 .ent) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl (.p 3)); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1 ++ [L (.m 3)] ++ padBlock Φ k 2)
        (opt := []) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl (.p 3))]; simp [modPref, L, P, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have hde_di : μ.val (L .de) ≠ L .de → ¬ SWants Φ hk μ (L .de) (L .di) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .de); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [L (.p 0), L (.p 2)] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hctx.pref (.inl .de)]; simp [modPref, L, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    have hdi_be : μ.val (L .di) ≠ L .di → ¬ SWants Φ hk μ (L .di) (lift (.inr (.inl (ModV.ent body)))) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .di); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [L .de] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .di)]; simp only [modPref, L, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hbe_p0 : μ.val (L .be) ≠ L .be → ¬ SWants Φ hk μ (L .be) (P 0 .ent) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .be); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0, L .mb1] ++ padBlock Φ k 2)
        (opt := [P 1 .ent]) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl .be)]; simp only [modPref, L, P, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have hbe_p1 : μ.val (L .be) ≠ L .be → ¬ SWants Φ hk μ (L .be) (P 1 .ent) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .be); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0, L .mb1] ++ padBlock Φ k 2 ++ [P 0 .ent])
        (opt := []) (pads := padBlock Φ k 3) hne
        (by rw [← hc, hctx.pref (.inl .be)]; simp only [modPref, L, P, List.append_assoc, List.cons_append, List.nil_append]) (by simp) (fun _ h => mem_padBlock_inr 3 h)
    have ho0_p1 : μ.val (L .o0) ≠ L .o0 → ¬ SWants Φ hk μ (L .o0) (L (.p 1)) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .o0); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [P 0 .out] ++ padBlock Φ k 0 ++ [L .mb0] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .o0)]; simp [modPref, L, P, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have ho1_p3 : μ.val (L .o1) ≠ L .o1 → ¬ SWants Φ hk μ (L .o1) (L (.p 3)) := by
      intro hne; dsimp only [L] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inl .o1); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [P 1 .out] ++ padBlock Φ k 0 ++ [L .mb1] ++ padBlock Φ k 1) (opt := []) (pads := padBlock Φ k 2) hne
        (by rw [← hc, hctx.pref (.inl .o1)]; simp [modPref, L, P, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 2 h)
    have hm_none : ∀ (j : Fin 4) z, μ.val (L (.m j)) ≠ L (.m j) → SWants Φ hk μ (L (.m j)) z → SWants Φ hk μ z (L (.m j)) → False := by
      intro j z hne hz1 hz2; dsimp only [L] at hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl (.m j)); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl (.m j))]; rfl) hne hz1 hz2
    have hmbt_none : ∀ z, μ.val (L .mbt) ≠ L .mbt → SWants Φ hk μ (L .mbt) z → SWants Φ hk μ z (L .mbt) → False := by
      intro z hne hz1 hz2; dsimp only [L] at hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .mbt); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .mbt)]; rfl) hne hz1 hz2
    have hmb0_none : ∀ z, μ.val (L .mb0) ≠ L .mb0 → SWants Φ hk μ (L .mb0) z → SWants Φ hk μ z (L .mb0) → False := by
      intro z hne hz1 hz2; dsimp only [L] at hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .mb0); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .mb0)]; rfl) hne hz1 hz2
    have hmb1_none : ∀ z, μ.val (L .mb1) ≠ L .mb1 → SWants Φ hk μ (L .mb1) z → SWants Φ hk μ z (L .mb1) → False := by
      intro z hne hz1 hz2; dsimp only [L] at hne hz1 hz2; obtain ⟨c, hc⟩ := hcore (.inl .mb1); rw [hc] at hne hz1 hz2
      exact two_adj_no_double_divorce hk hacc hpad (by rw [← hc, hctx.pref (.inl .mb1)]; rfl) hne hz1 hz2
    have hPout : ∀ (i : Fin 4) (r : QBFV Φ k),
        (∀ pv, qbfPref Φ k (P i pv) = portPref Φ k (match i with | ⟨0, _⟩ => L .be | ⟨1, _⟩ => L .be | ⟨2, _⟩ => L (.p 1) | ⟨3, _⟩ => L (.p 3))
          r (portTv Φ k v (match i with | ⟨0, _⟩ => .r0 | ⟨1, _⟩ => .r1 | ⟨2, _⟩ => .f01 | ⟨3, _⟩ => .f10)
            (match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0))
          (portTu Φ k v (match i with | ⟨0, _⟩ => .r0 | ⟨1, _⟩ => .r1 | ⟨2, _⟩ => .f01 | ⟨3, _⟩ => .f10)
            (match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0)) (P i) pv) →
        μ.val (P i .out) ≠ P i .out → ¬ SWants Φ hk μ (P i .out) r := by
      intro i r hp hne; dsimp only [P] at hne ⊢; obtain ⟨c, hc⟩ := hcore (.inr (.inr (i, .out))); rw [hc] at hne ⊢
      exact not_swants_of_near_end hk hacc hpad (u := c)
        (l1 := [P i .d] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by rw [← hc, hp .out]; simp [portPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | ent =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((rfl | hp0) | rfl) | hp1
        · exact hcaller hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hent_p0 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      | de =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((rfl | rfl) | hp0) | rfl) | hp1
        · exact hp0_de hy h2
        · exact hp2_de hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hde_di hu h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      | di =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
        · exact hde_di hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hmbt_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact hdi_be hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
      | mbt => exact hmbt_none y hu h1 h2
      | be =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((((rfl | hp0) | rfl) | hp1) | (rfl | rfl)) | hp2) | (rfl | rfl)) | hp3
        · exact modOut_not_swants_ret hk body (modCtx_forall_body hctx) (fun w => hcore (.inr (.inl w))) hacc hpad hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hmbt_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact hmb0_none _ hy h2 h1
        · exact hmb1_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
        · exact hbe_p0 hu h1
        · exact hbe_p1 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2
      | mb0 => exact hmb0_none y hu h1 h2
      | o0 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
        · exact hPout 0 (L .o0) (fun w => by rw [hctx.pref (.inr (.inr (0, w)))]; rfl) hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hmb0_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact ho0_p1 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
      | mb1 => exact hmb1_none y hu h1 h2
      | o1 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
        · exact hPout 1 (L .o1) (fun w => by rw [hctx.pref (.inr (.inr (1, w)))]; rfl) hy h2
        · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
        · exact hmb1_none _ hy h2 h1
        · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
        · exact ho1_p3 hu h1
        · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
      | m j => exact hm_none j y hu h1 h2
      | p j =>
        fin_cases j
        · simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
          · exact hent_p0 hy h2
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hm_none 0 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · exact hp0_de hu h1
          · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
        · simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((((rfl | hp0) | rfl) | hp1) | rfl) | hp2) | rfl) | hp3
          · exact ho0_p1 hy h2
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hm_none 0 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · exact hm_none 1 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
          · exact hp1_p2 hu h1
          · exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2
        · simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((((rfl | hp0) | rfl) | hp1) | rfl) | hp2) | rfl) | hp3
          · exact hPout 2 (L (.p 2)) (fun w => by rw [hctx.pref (.inr (.inr (2, w)))]; rfl) hy h2
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hm_none 1 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · exact hm_none 2 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
          · exact hp2_de hu h1
          · exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2
        · simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((((rfl | hp0) | rfl) | hp1) | rfl) | hp2) | rfl) | hp3
          · exact ho1_p3 hy h2
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hm_none 2 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · exact hm_none 3 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
          · exact hp3_p3 hu h1
          · exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2
        · simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((rfl | hp0) | rfl) | hp1) | rfl) | hp2
          · exact hPout 3 (L (.p 4)) (fun w => by rw [hctx.pref (.inr (.inr (3, w)))]; rfl) hy h2
          · exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
          · exact hm_none 3 _ hy h2 h1
          · exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
          · exact modOut_not_swants_ret hk (.forallVar v s0 s1 body) hctx hcore hacc hpad hu h1
          · exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
    · exact ih (modCtx_forall_body hctx) (fun w => hcore (.inr (.inl w))) hdi_be z hu h1 h2
    · fin_cases i
      · exact port_no_double_divorce hk v .r0 s0 (fun w => by rw [hctx.pref (.inr (.inr (0, w)))]; rfl) (fun w => hcore (.inr (.inr (0, w)))) hacc hpad hbe_p0 pv hu hy h1 h2
      · exact port_no_double_divorce hk v .r1 s1 (fun w => by rw [hctx.pref (.inr (.inr (1, w)))]; rfl) (fun w => hcore (.inr (.inr (1, w)))) hacc hpad hbe_p1 pv hu hy h1 h2
      · exact port_no_double_divorce hk v .f01 0 (fun w => by rw [hctx.pref (.inr (.inr (2, w)))]; rfl) (fun w => hcore (.inr (.inr (2, w)))) hacc hpad hp1_p2 pv hu hy h1 h2
      · exact port_no_double_divorce hk v .f10 0 (fun w => by rw [hctx.pref (.inr (.inr (3, w)))]; rfl) (fun w => hcore (.inr (.inr (3, w)))) hacc hpad hp3_p3 pv hu hy h1 h2

theorem qbfGraph_no_double_divorce (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    {u v : QBFV Φ k} (hbp : IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ u v) :
    μ.val u = u ∨ μ.val v = v := by
  by_contra h
  push_neg at h
  rcases h with ⟨hu, hv⟩
  obtain ⟨h1, h2⟩ := (isKBlockingPair_iff_swants Φ hk).mp hbp
  rcases u with (r | w | b) | p
  · exact root_no_double_divorce hk hacc hpad r hu hv h1 h2
  · have hsrc : μ.val (.inl (.root .src)) ≠ .inl (.root .src) →
        ¬ SWants Φ hk μ (.inl (.root .src)) (.inl (.mod (ModV.ent (compileProg Φ)))) := by
      intro hne
      exact not_swants_of_near_end hk hacc hpad (u := .root .src)
        (l1 := [.inl (.root .mr)] ++ padBlock Φ k 0) (opt := []) (pads := padBlock Φ k 1) hne
        (by simp [qbfPref, corePref, rootPref, List.append_assoc]) (by simp) (fun _ h => mem_padBlock_inr 1 h)
    exact mod_no_double_divorce hk (compileProg Φ) (modCtx_top Φ k) (fun z => ⟨.mod z, rfl⟩)
      hacc hpad hsrc w hu hv h1 h2
  · exact bit_no_double_divorce hk hacc hpad b hu hv h1 h2
  · exact not_swants_pad hk hpad p v h1

theorem inv_no_double_divorce (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {div : Option (PortId Φ)} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)} (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (h : InvAt Φ k a br div τ μ)
    {u v : QBFV Φ k} (hbp : IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ u v) :
    u = τ ∨ v = τ := by
  rcases qbfGraph_no_double_divorce Φ hk hacc h.1 hbp with hu | hv
  · exact Or.inl (by_contra fun hne => (inv_unique_single Φ h).2 u hne hu)
  · exact Or.inr (by_contra fun hne => (inv_unique_single Φ h).2 v hne hv)

-- Section 9: Single-Step Invariant Preservation (`inv_step`) and Soundness Lemmas

theorem blockingMove_symm {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  apply Subtype.ext; ext x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  · by_cases hxj : x = j
    · subst hxj; simp [hij.symm]
    · simp only [hxi, hxj, ↓reduceIte, or_comm]

theorem isKBlockingPair_symm {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {u v : QBFV Φ k} (h : IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ u v) :
    IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ v u := by
  refine ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.2]), h.2.2.2, h.2.2.1⟩

theorem blockingMove_apply_old {α : Type*} [DecidableEq α] (μ : Matching α) {τ v : α}
    (hτ : μ.val τ = τ) (hne : τ ≠ v) (hneq : μ.val τ ≠ v) (hv : μ.val v ≠ v) :
    (blockingMove μ hne hneq).val (μ.val v) = μ.val v := by
  have h1 : μ.val v ≠ τ := fun h => hne (by have h' := congrArg μ.val h; rw [μ.2, hτ] at h'; exact h'.symm)
  simp [blockingMove, blockingMoveFun, h1, hv]

theorem blockingMove_apply_other' {α : Type*} [DecidableEq α] (μ : Matching α) {τ v x : α}
    (hτ : μ.val τ = τ) (hne : τ ≠ v) (hneq : μ.val τ ≠ v)
    (hxτ : x ≠ τ) (hxv : x ≠ v) (hxw : x ≠ μ.val v) :
    (blockingMove μ hne hneq).val x = μ.val x := by
  exact blockingMove_apply_other μ hne hneq hxτ hxv (by rwa [hτ]) hxw

theorem padsPaired_blockingMove {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ) {τ v : QBFV Φ k} (hτ : μ.val τ = τ)
    (hne : τ ≠ v) (hneq : μ.val τ ≠ v) (hv : SWants Φ hk μ v τ) :
    PadsPaired Φ k (blockingMove μ hne hneq) := by
  intro p
  have hp_ne_τ : (.inr p : QBFV Φ k) ≠ τ := by
    intro h; rw [← h, hpad p] at hτ
    have : padMate p = p := by injection hτ
    exact padMate_ne p this
  have hp_ne_v : (.inr p : QBFV Φ k) ≠ v := by
    rintro rfl; exact not_swants_pad hk hpad p τ hv
  have hp_ne_w : (.inr p : QBFV Φ k) ≠ μ.val v := by
    intro h
    have hsym : μ.val (.inr p) = v := by rw [h, μ.2]
    rw [hpad p] at hsym
    rw [← hsym] at hv
    exact not_swants_pad hk hpad (padMate p) τ hv
  rw [blockingMove_apply_other' μ hτ hne hneq hp_ne_τ hp_ne_v hp_ne_w, hpad p]

theorem not_swants_of_eq {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {x y : QBFV Φ k} (h : μ.val x = y) : ¬ SWants Φ hk μ x y := by
  rintro ⟨_, hgap⟩; rw [h] at hgap; omega

theorem not_swants_of_before {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {x y : QBFV Φ k} {l1 l2 l3 : List (QBFV Φ k)}
    (heq : qbfPref Φ k x = l1 ++ μ.val x :: l2 ++ y :: l3) : ¬ SWants Φ hk μ x y := by
  rintro ⟨_, hgap⟩; exact qbfRank_not_gap_rev hk heq hgap

theorem not_swants_of_gap_lt {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {x y : QBFV Φ k} {l1 l2 l3 : List (QBFV Φ k)}
    (heq : qbfPref Φ k x = l1 ++ y :: l2 ++ μ.val x :: l3) (hlt : l2.length + 1 < k) :
    ¬ SWants Φ hk μ x y := by
  rintro ⟨_, hgap⟩; exact qbfRank_not_gap_pair hk heq hlt hgap

theorem sinkCyc_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {entry : QBFV Φ k}
    {lift : SinkV → QBFV Φ k} (hinj : Function.Injective lift)
    (hpref : ∀ s, qbfPref Φ k (lift s) = sinkPref Φ k entry lift s)
    {τ v : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hs : SinkCyc entry lift τ μ) (hτ : μ.val τ = τ)
    (hne : τ ≠ v) (hneq : μ.val τ ≠ v)
    (h1 : SWants Φ hk μ τ v) (h2 : SWants Φ hk μ v τ) :
    ∃ τ', SinkCyc entry lift τ' (blockingMove μ hne hneq) ∧
      ∀ z, (∀ s, z ≠ lift s) → (blockingMove μ hne hneq).val z = μ.val z := by
  rcases hs with ⟨hd, ⟨rfl, ha, hbc⟩ | ⟨rfl, hb, hac⟩ | ⟨rfl, hc, hab⟩⟩
  · have hmem := h1.1; rw [hpref .a] at hmem
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | rfl) | hp0) | rfl) | hp1
    · exfalso; exact not_swants_of_before hk (l1 := []) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
        (by rw [hpref .d, hd]; simp [sinkPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_before hk (l1 := []) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
        (by rw [hpref .c, match_symm hbc]; simp [sinkPref, List.append_assoc]) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · refine ⟨lift .c, ⟨?_, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩, ?_⟩
      · rw [blockingMove_apply_other' μ hτ hne hneq (fun h => by cases hinj h) (fun h => by cases hinj h)
          (by rw [hbc]; exact fun h => by cases hinj h), hd]
      · rw [← hbc]; exact blockingMove_apply_old μ hτ hne hneq (by rw [hbc]; exact fun h => by cases hinj h)
      · exact blockingMove_apply_left μ hne hneq
      · intro z hz
        exact blockingMove_apply_other' μ hτ hne hneq (hz .a) (hz .b) (by rw [hbc]; exact hz .c)
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
  · have hmem := h1.1; rw [hpref .b] at hmem
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exfalso; exact not_swants_of_before hk (l1 := [lift .d]) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
        (by rw [hpref .a, hac]; simp [sinkPref, List.append_assoc]) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · refine ⟨lift .a, ⟨?_, Or.inl ⟨rfl, ?_, ?_⟩⟩, ?_⟩
      · rw [blockingMove_apply_other' μ hτ hne hneq (fun h => by cases hinj h) (fun h => by cases hinj h)
          (by rw [match_symm hac]; exact fun h => by cases hinj h), hd]
      · rw [← match_symm hac]; exact blockingMove_apply_old μ hτ hne hneq (by rw [match_symm hac]; exact fun h => by cases hinj h)
      · exact blockingMove_apply_left μ hne hneq
      · intro z hz
        exact blockingMove_apply_other' μ hτ hne hneq (hz .b) (hz .c) (by rw [match_symm hac]; exact hz .a)
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
  · have hmem := h1.1; rw [hpref .c] at hmem
    simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exfalso; exact not_swants_of_before hk (l1 := []) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
        (by rw [hpref .b, match_symm hab]; simp [sinkPref, List.append_assoc]) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · refine ⟨lift .b, ⟨?_, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩, ?_⟩
      · rw [blockingMove_apply_other' μ hτ hne hneq (fun h => by cases hinj h) (fun h => by cases hinj h)
          (by rw [hab]; exact fun h => by cases hinj h), hd]
      · rw [← hab]; exact blockingMove_apply_old μ hτ hne hneq (by rw [hab]; exact fun h => by cases hinj h)
      · exact blockingMove_apply_right μ hne hneq
      · intro z hz
        exact blockingMove_apply_other' μ hτ hne hneq (hz .c) (hz .a) (by rw [hab]; exact hz .b)
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)

theorem portDiv_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {caller ret tv tu : QBFV Φ k} {lift : PortV → QBFV Φ k} (hinj : Function.Injective lift)
    (hpref : ∀ u, qbfPref Φ k (lift u) = portPref Φ k caller ret tv tu lift u)
    {τ v : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hpd : PortDiv lift tu τ μ) (hτ : μ.val τ = τ)
    (hne : τ ≠ v) (hneq : μ.val τ ≠ v)
    (h1 : SWants Φ hk μ τ v) (h2 : SWants Φ hk μ v τ) :
    ∃ τ', PortDiv lift tu τ' (blockingMove μ hne hneq) ∧
      ∀ z, (∀ pv, z ≠ lift pv) → (blockingMove μ hne hneq).val z = μ.val z := by
  rcases hpd with ⟨hent, hxi, hdo, hct, htin, hst⟩
  have hkeep : ∀ (u1 u2 u3 : PortV), τ = lift u1 → v = lift u2 → μ.val v = lift u3 →
      ∀ z, (∀ pv, z ≠ lift pv) → (blockingMove μ hne hneq).val z = μ.val z := by
    intro u1 u2 u3 h1' h2' h3' z hz
    exact blockingMove_apply_other' μ hτ hne hneq (h1' ▸ hz u1) (h2' ▸ hz u2) (h3' ▸ hz u3)
  rcases hst with ⟨rfl, hh, heq, htq⟩ | ⟨rfl, hq, hhe, htq⟩ | ⟨hhe, htq⟩
  · have hmem := h1.1; rw [hpref .h] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | rfl) | hp1
    · exfalso; exact not_swants_of_before hk (l1 := []) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
        (by rw [hpref .c_, hct]; simp [portPref, List.append_assoc]) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · have hfr : ∀ u : PortV, u ≠ .h → u ≠ .e → u ≠ .q → (blockingMove μ hne hneq).val (lift u) = μ.val (lift u) :=
        fun u a b c => blockingMove_apply_other' μ hτ hne hneq (fun h => a (hinj h)) (fun h => b (hinj h)) (by rw [heq]; exact fun h => c (hinj h))
      refine ⟨lift .q, ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, Or.inr (Or.inl ⟨rfl, ?_, ?_, ⟨?_, ?_⟩⟩)⟩, hkeep .h .e .q rfl rfl heq⟩
      · rw [hfr .ent (by decide) (by decide) (by decide), hent]
      · rw [hfr .x (by decide) (by decide) (by decide), hxi]
      · rw [hfr .d (by decide) (by decide) (by decide), hdo]
      · rw [hfr .c_ (by decide) (by decide) (by decide), hct]
      · rw [hfr (.tin .d) (by decide) (by decide) (by decide), htin.1]
      · rw [hfr (.tin .b) (by decide) (by decide) (by decide), htin.2]
      · rw [← heq]; exact blockingMove_apply_old μ hτ hne hneq (by rw [heq]; exact fun h => by cases hinj h)
      · exact blockingMove_apply_left μ hne hneq
      · rw [hfr (.tq .d) (by decide) (by decide) (by decide), htq.1]
      · rw [hfr (.tq .b) (by decide) (by decide) (by decide), htq.2]
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
  · have hmem := h1.1; rw [hpref .q] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hp0) | (rfl | rfl)) | hp1
    · exfalso; exact not_swants_of_before hk (l1 := []) (l2 := padBlock Φ k 0) (l3 := [lift .d] ++ padBlock Φ k 1)
        (by rw [hpref .e, match_symm hhe]; simp [portPref, List.append_assoc]) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · exfalso; exact not_swants_of_gap_lt hk (l1 := []) (l2 := padBlock0m1 Φ k) (l3 := [lift .x] ++ padBlock Φ k 1)
        (by rw [hpref .s, match_symm hent]; simp [portPref, List.append_assoc]) (by simp [padBlock0m1]; omega) h2
    · have hfr : ∀ u : PortV, u ≠ .q → u ≠ .tq .d → u ≠ .tq .a → (blockingMove μ hne hneq).val (lift u) = μ.val (lift u) :=
        fun u a b c => blockingMove_apply_other' μ hτ hne hneq (fun h => a (hinj h)) (fun h => b (hinj h)) (by rw [htq.1]; exact fun h => c (hinj h))
      refine ⟨lift (.tq .a), ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, Or.inr (Or.inr ⟨?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩)⟩, hkeep .q (.tq .d) (.tq .a) rfl rfl htq.1⟩
      · rw [hfr .ent (by decide) (by decide) (by decide), hent]
      · rw [hfr .x (by decide) (by decide) (by decide), hxi]
      · rw [hfr .d (by decide) (by decide) (by decide), hdo]
      · rw [hfr .c_ (by decide) (by decide) (by decide), hct]
      · rw [hfr (.tin .d) (by decide) (by decide) (by decide), htin.1]
      · rw [hfr (.tin .b) (by decide) (by decide) (by decide), htin.2]
      · rw [hfr .h (by decide) (by decide) (by decide), hhe]
      · exact blockingMove_apply_right μ hne hneq
      · rw [← htq.1]; exact blockingMove_apply_old μ hτ hne hneq (by rw [htq.1]; exact fun h => by cases hinj h)
      · rw [hfr (.tq .b) (by decide) (by decide) (by decide), htq.2]
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
  · obtain ⟨τ', htq', hfr⟩ := sinkCyc_step hk (fun s1 s2 h => by injection hinj h)
      (fun s => by rw [hpref (.tq s)]; rfl) hpad htq hτ hne hneq h1 h2
    refine ⟨τ', ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, Or.inr (Or.inr ⟨?_, htq'⟩)⟩, fun z hz => hfr z (fun s => hz (.tq s))⟩
    · rw [hfr _ (fun s h => by cases hinj h), hent]
    · rw [hfr _ (fun s h => by cases hinj h), hxi]
    · rw [hfr _ (fun s h => by cases hinj h), hdo]
    · rw [hfr _ (fun s h => by cases hinj h), hct]
    · rw [hfr _ (fun s h => by cases hinj h), htin.1]
    · rw [hfr _ (fun s h => by cases hinj h), htin.2]
    · rw [hfr _ (fun s h => by cases hinj h), hhe]

theorem sinkRest_congr {Φ : QBF} {k : ℕ} {lift : SinkV → QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ s, μ'.val (lift s) = μ.val (lift s))
    (hs : SinkRest lift μ) : SinkRest lift μ' := ⟨by rw [h, hs.1], by rw [h, hs.2]⟩

theorem sinkCyc_congr {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    {τ : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)} (h : ∀ s, μ'.val (lift s) = μ.val (lift s))
    (hs : SinkCyc entry lift τ μ) : SinkCyc entry lift τ μ' := by
  rcases hs with ⟨hd, ⟨rfl, ha, hbc⟩ | ⟨rfl, hb, hac⟩ | ⟨rfl, hc, hab⟩⟩
  · exact ⟨by rw [h, hd], Or.inl ⟨rfl, by rw [h, ha], by rw [h, hbc]⟩⟩
  · exact ⟨by rw [h, hd], Or.inr (Or.inl ⟨rfl, by rw [h, hb], by rw [h, hac]⟩)⟩
  · exact ⟨by rw [h, hd], Or.inr (Or.inr ⟨rfl, by rw [h, hc], by rw [h, hab]⟩)⟩

theorem portRestState_congr {Φ : QBF} {k : ℕ} {lift : PortV → QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortRestState lift μ) : PortRestState lift μ' := fun u => by rw [h, hp u]

theorem portDiv_congr {Φ : QBF} {k : ℕ} {lift : PortV → QBFV Φ k} {tu τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortDiv lift tu τ μ) : PortDiv lift tu τ μ' := by
  rcases hp with ⟨h1, h2, h3, h4, htin, hst⟩
  refine ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) htin, ?_⟩
  rcases hst with ⟨rfl, hh, heq, htq⟩ | ⟨rfl, hq, hhe, htq⟩ | ⟨hhe, htq⟩
  · exact Or.inl ⟨rfl, by rw [h, hh], by rw [h, heq], sinkRest_congr (fun s => h (.tq s)) htq⟩
  · exact Or.inr (Or.inl ⟨rfl, by rw [h, hq], by rw [h, hhe], sinkRest_congr (fun s => h (.tq s)) htq⟩)
  · exact Or.inr (Or.inr ⟨by rw [h, hhe], sinkCyc_congr (fun s => h (.tq s)) htq⟩)

theorem portQuietDiv_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)} {τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortQuietDiv Φ k v kind slot lift div τ μ) :
    PortQuietDiv Φ k v kind slot lift div τ μ' := by
  unfold PortQuietDiv at hp ⊢
  split_ifs at hp ⊢
  · exact portDiv_congr h hp
  · exact portRestState_congr h hp

theorem portQuietDiv_change_τ {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {lift : PortV → QBFV Φ k} {τ τ' : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hp : PortQuietDiv Φ k v kind slot lift none τ μ) :
    PortQuietDiv Φ k v kind slot lift none τ' μ := by
  simpa [PortQuietDiv] using hp

theorem modQuietDiv_congr {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)} {a : Fin Φ.qprefix.length → Bool}
    {τ : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hm : ModQuietDiv Φ k M lift div a τ μ) : ModQuietDiv Φ k M lift div a τ μ' := by
  induction M with
  | noop => rw [ModQuietDiv] at hm ⊢; rw [h, hm]
  | fail =>
    rcases hm with ⟨h1, h2, h3⟩
    exact ⟨by rw [h, h1], by rw [h, h2], sinkRest_congr (fun s => h (FailV.sink s)) h3⟩
  | port v kind slot => exact portQuietDiv_congr h hm
  | seq2 m0 m1 ih0 ih1 =>
    rcases hm with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], ih0 (fun z => h (.inr (.inl z))) h4, ih1 (fun z => h (.inr (.inr z))) h5⟩
  | choice m0 m1 ih0 ih1 =>
    rcases hm with ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [h, h1], by rw [h, h2], ih0 (fun z => h (.inr (.inl z))) h3, ih1 (fun z => h (.inr (.inr z))) h4⟩
  | forallVar v s0 s1 body ih =>
    rcases hm with ⟨ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb, hp0, hp1, hp2, hp3⟩
    exact ⟨ha, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5],
      by rw [h, h6], by rw [h, h7], by rw [h, h8], by rw [h, h9], ih (fun z => h (.inr (.inl z))) hb,
      portQuietDiv_congr (fun pv => h (.inr (.inr (0, pv)))) hp0,
      portQuietDiv_congr (fun pv => h (.inr (.inr (1, pv)))) hp1,
      portQuietDiv_congr (fun pv => h (.inr (.inr (2, pv)))) hp2,
      portQuietDiv_congr (fun pv => h (.inr (.inr (3, pv)))) hp3⟩

theorem modQuietDiv_change_τ {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {a : Fin Φ.qprefix.length → Bool} {τ τ' : QBFV Φ k}
    {μ : Matching (QBFV Φ k)} (hm : ModQuietDiv Φ k M lift none a τ μ) :
    ModQuietDiv Φ k M lift none a τ' μ := by
  induction M with
  | noop => exact hm
  | fail => exact hm
  | port v kind slot => exact portQuietDiv_change_τ hm
  | seq2 m0 m1 ih0 ih1 => exact ⟨hm.1, hm.2.1, hm.2.2.1, ih0 hm.2.2.2.1, ih1 hm.2.2.2.2⟩
  | choice m0 m1 ih0 ih1 => exact ⟨hm.1, hm.2.1, ih0 hm.2.2.1, ih1 hm.2.2.2⟩
  | forallVar v s0 s1 body ih =>
    rcases hm with ⟨ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb, hp0, hp1, hp2, hp3⟩
    exact ⟨ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, ih hb,
      portQuietDiv_change_τ hp0, portQuietDiv_change_τ hp1, portQuietDiv_change_τ hp2, portQuietDiv_change_τ hp3⟩

theorem modReturned_congr {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ μ' : Matching (QBFV Φ k)}
    (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hm : ModReturned Φ k M caller ret lift a_in a μ) :
    ModReturned Φ k M caller ret lift a_in a μ' := by
  cases M with
  | noop => exact ⟨hm.1, by rw [h, hm.2.1], by rw [h, hm.2.2]⟩
  | fail => exact hm
  | port v kind slot =>
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], by rw [h, h6], by rw [h, h7],
      sinkRest_congr (fun s => h (.tin s)) h8, sinkRest_congr (fun s => h (.tq s)) h9⟩
  | seq2 m0 m1 =>
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5],
      modQuietDiv_congr m0 (fun z => h (.inr (.inl z))) h6,
      modQuietDiv_congr m1 (fun z => h (.inr (.inr z))) h7⟩
  | choice m0 m1 =>
    rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, by rw [h, h2], by rw [h, h3], by rw [h, h4],
      modQuietDiv_congr m0 (fun z => h (.inr (.inl z))) h5,
      modQuietDiv_congr m1 (fun z => h (.inr (.inr z))) h6⟩
  | forallVar v s0 s1 body =>
    rcases hm with ⟨hs, ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb, hp0, hp1, hp2, hp3⟩
    exact ⟨hs, ha, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5],
      by rw [h, h6], by rw [h, h7], by rw [h, h8], by rw [h, h9], by rw [h, h10],
      modQuietDiv_congr body (fun z => h (.inr (.inl z))) hb,
      portRestState_congr (fun pv => h (.inr (.inr (0, pv)))) hp0,
      portRestState_congr (fun pv => h (.inr (.inr (1, pv)))) hp1,
      portRestState_congr (fun pv => h (.inr (.inr (2, pv)))) hp2,
      portRestState_congr (fun pv => h (.inr (.inr (3, pv)))) hp3⟩

theorem bitClosed_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {val : Bool}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ i hi, μ'.val (bitV Φ k v i hi) = μ.val (bitV Φ k v i hi))
    (hb : BitClosed Φ k v val μ) : BitClosed Φ k v val μ' :=
  fun idx => by simpa [bitV] using (h idx.val idx.isLt).trans (hb idx)

theorem bitSplit_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {a_i b_i : ℕ}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ i hi, μ'.val (bitV Φ k v i hi) = μ.val (bitV Φ k v i hi))
    (hb : BitSplit Φ k v a_i b_i μ) : BitSplit Φ k v a_i b_i μ' :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun idx hne1 hne2 => by simpa [bitV] using (h idx.val idx.isLt).trans (hb.2.2.2 idx hne1 hne2)⟩

theorem bitInv_congr {Φ : QBF} {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {div : Option (PortId Φ)} {τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (h : ∀ v i hi, μ'.val (bitV Φ k v i hi) = μ.val (bitV Φ k v i hi))
    (hb : BitInv Φ k a br div τ μ) : BitInv Φ k a br div τ μ' := by
  refine ⟨hb.1, fun v => ?_⟩
  have hv := hb.2 v
  cases br with
  | none => exact bitClosed_congr (h v) hv
  | some req =>
    dsimp only at hv ⊢
    split_ifs at hv ⊢ with hveq
    · rcases hv with ⟨ai, bi, hbi, hsp, hord, hmode⟩
      refine ⟨ai, bi, hbi, bitSplit_congr (h v) hsp, hord, ?_⟩
      cases hm : req.mode with
      | both =>
        rw [hm] at hmode; rcases hmode with ⟨hd, f, hf, htv, htu⟩
        refine ⟨hd, f, hf, ?_, ?_⟩
        · rw [← htv]; exact h req.pid.v _ _
        · rw [← htu]; exact h req.pid.v _ _
      | inOnly =>
        rw [hm] at hmode; rcases hmode with ⟨⟨f, hf, htv⟩, hrest⟩
        refine ⟨⟨f, hf, by rw [← htv]; exact h req.pid.v _ _⟩, ?_⟩
        rcases hrest with ⟨hd, hτ, hbb⟩ | ⟨dpid, hd, hdv, hne, hbi', g, hg, hbc⟩
        · exact Or.inl ⟨hd, hτ, by rw [h v bi hbi, hbb]⟩
        · exact Or.inr ⟨dpid, hd, hdv, hne, hbi', g, hg, by rw [h v bi hbi, hbc]⟩
      | cOnly =>
        rw [hm] at hmode; rcases hmode with ⟨⟨f, hf, htu⟩, hrest⟩
        refine ⟨⟨f, hf, by rw [← htu]; exact h req.pid.v _ _⟩, ?_⟩
        rcases hrest with ⟨hd, hτ, hbb⟩ | ⟨dpid, hd, hdv, hne, hbi', g, hg, hbc⟩
        · exact Or.inl ⟨hd, hτ, by rw [h v bi hbi, hbb]⟩
        · exact Or.inr ⟨dpid, hd, hdv, hne, hbi', g, hg, by rw [h v bi hbi, hbc]⟩
    · exact bitClosed_congr (h v) hv

theorem portCoreGeom_congr {Φ : QBF} {k : ℕ} {tv tu : QBFV Φ k} {lift : PortV → QBFV Φ k}
    {pk : PortCoreKind} {τ : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortCoreGeom tv tu lift pk τ μ) : PortCoreGeom tv tu lift pk τ μ' := by
  cases pk with
  | sSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  | inSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  | tinCyc => rcases hp with ⟨h1, h2, h3, h4, h5⟩; exact ⟨sinkCyc_congr (fun s => h (.tin s)) h1, by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tq s)) h5⟩
  | inBit => rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  | hSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩
  | qSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩
  | tqCyc => rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨sinkCyc_congr (fun s => h (.tq s)) h1, by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6⟩
  | xSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩
  | cBit => rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  | cSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  | eSing => rcases hp with ⟨rfl, h1, h2, h3, h4, h5, h6⟩; exact ⟨rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩

theorem portActive_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {caller : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortActive Φ k v kind slot caller lift div a_in a br τ μ) :
    PortActive Φ k v kind slot caller lift div a_in a br τ μ' := by
  refine ⟨by rw [h, hp.1], ?_⟩
  rcases hp.2 with ⟨hd, hb, hs, rfl, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hd, pk, hg, hsem, hbr, hnd⟩
  · exact Or.inl ⟨hd, hb, hs, rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩
  · exact Or.inr ⟨by rw [h, hd], pk, portCoreGeom_congr h hg, hsem, hbr, hnd⟩

theorem portUnwind_congr {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortUnwind Φ k v kind slot ret lift div a_in a br τ μ) :
    PortUnwind Φ k v kind slot ret lift div a_in a br τ μ' := by
  refine ⟨hp.1, by rw [h, hp.2.1], ?_⟩
  rcases hp.2.2 with ⟨hd, hb, rfl, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hd, hb, rfl, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hd, pk, hg, hbr, hnd⟩
  · exact Or.inl ⟨hd, hb, rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩
  · exact Or.inr (Or.inl ⟨hd, hb, rfl, by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4], by rw [h, h5], sinkRest_congr (fun s => h (.tin s)) h6, sinkRest_congr (fun s => h (.tq s)) h7⟩)
  · exact Or.inr (Or.inr ⟨by rw [h, hd], pk, portCoreGeom_congr h hg, hbr, hnd⟩)

theorem modUnwind_congr {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)} (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hm : ModUnwind Φ k M ret lift div a_in a br τ μ) :
    ModUnwind Φ k M ret lift div a_in a br τ μ' := by
  cases M with
  | noop => rcases hm with ⟨h1, h2, h3, rfl, h4, h5⟩; exact ⟨h1, h2, h3, rfl, by rw [h, h4], by rw [h, h5]⟩
  | fail => exact hm
  | port v kind slot => exact portUnwind_congr h hm
  | seq2 m0 m1 =>
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, hst⟩
    refine ⟨h1, h2, h3, by rw [h, h4], modQuietDiv_congr m0 (fun z => h (.inr (.inl z))) h5, modQuietDiv_congr m1 (fun z => h (.inr (.inr z))) h6, ?_⟩
    rcases hst with ⟨rfl, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩
    · exact Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3]⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3]⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3]⟩)
  | choice m0 m1 =>
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, hst⟩
    refine ⟨h1, h2, h3, by rw [h, h4], modQuietDiv_congr m0 (fun z => h (.inr (.inl z))) h5, modQuietDiv_congr m1 (fun z => h (.inr (.inr z))) h6, ?_⟩
    rcases hst with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩
    · exact Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2]⟩
    · exact Or.inr ⟨rfl, by rw [h, a1], by rw [h, a2]⟩
  | forallVar v s0 s1 body =>
    rcases hm with ⟨h1, h2, h3, h4, h5, hdisp, hb, hp0, hp1, hp2, hp3, hst⟩
    refine ⟨h1, h2, h3, h4, by rw [h, h5], ⟨by rw [h, hdisp.1], by rw [h, hdisp.2.1], by rw [h, hdisp.2.2.1], by rw [h, hdisp.2.2.2]⟩,
      modQuietDiv_congr body (fun z => h (.inr (.inl z))) hb,
      portRestState_congr (fun pv => h (.inr (.inr (0, pv)))) hp0,
      portRestState_congr (fun pv => h (.inr (.inr (1, pv)))) hp1,
      portRestState_congr (fun pv => h (.inr (.inr (2, pv)))) hp2,
      portRestState_congr (fun pv => h (.inr (.inr (3, pv)))) hp3, ?_⟩
    rcases hst with ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, a1, a2, a3, a4, a5⟩
    · exact Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3], by rw [h, a4], by rw [h, a5]⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3], by rw [h, a4], by rw [h, a5]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3], by rw [h, a4], by rw [h, a5]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3], by rw [h, a4], by rw [h, a5]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [h, a1], by rw [h, a2], by rw [h, a3], by rw [h, a4], by rw [h, a5]⟩)))

theorem modQuiet_enter {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} (hinj : Function.Injective lift)
    (hdisj : ∀ u, lift u ≠ caller)
    {a : Fin Φ.qprefix.length → Bool} {μ : Matching (QBFV Φ k)}
    (hq : ModQuietDiv Φ k M lift none a caller μ)
    (hcaller : μ.val caller = caller)
    (hne : caller ≠ lift (ModV.ent M)) (hneq : μ.val caller ≠ lift (ModV.ent M)) :
    let μ' := blockingMove μ hne hneq
    let τ' := μ.val (lift (ModV.ent M))
    ModActive Φ k M caller ret lift none a a none τ' μ' ∧
      ∀ z, z ≠ caller → (∀ u, z ≠ lift u) → μ'.val z = μ.val z := by
  intro μ' τ'
  have hfr_out : ∀ z, z ≠ caller → (∀ u, z ≠ lift u) → μ'.val z = μ.val z := by
    intro z hzc hzl
    refine blockingMove_apply_other' μ hcaller hne hneq hzc (hzl (ModV.ent M)) ?_
    cases M with
    | noop => dsimp only [ModV.ent]; rw [ModQuietDiv] at hq; rw [hq]; exact hzl NoopV.out
    | fail => dsimp only [ModV.ent]; rw [hq.1]; exact hzl FailV.inp
    | port v kind slot =>
      dsimp only [ModV.ent]
      have hp : PortRestState lift μ := by simpa [ModQuietDiv, PortQuietDiv] using hq
      rw [hp .ent]; exact hzl .s
    | seq2 m0 m1 => dsimp only [ModV.ent]; rw [hq.1]; exact hzl (.inl .p0)
    | choice m0 m1 => dsimp only [ModV.ent]; rw [hq.1]; exact hzl (.inl .inp)
    | forallVar v s0 s1 body => dsimp only [ModV.ent]; rw [hq.2.1]; exact hzl (.inl (.p 0))
  refine ⟨?_, hfr_out⟩
  cases M with
  | noop =>
    rw [ModQuietDiv] at hq
    refine ⟨rfl, rfl, rfl, blockingMove_apply_right μ hne hneq, hq, ?_⟩
    rw [← hq]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [hq]; exact fun h => by cases hinj h)
  | fail =>
    rcases hq with ⟨h1, h2, h3⟩
    have hfr : ∀ u : FailV, u ≠ .ent → u ≠ .inp → μ'.val (lift u) = μ.val (lift u) :=
      fun u ha hb => blockingMove_apply_other' μ hcaller hne hneq (hdisj u) (fun h => ha (hinj h)) (by dsimp only [ModV.ent]; rw [h1]; exact fun h => hb (hinj h))
    refine ⟨rfl, rfl, blockingMove_apply_right μ hne hneq, by rw [hfr .om (by intro h; cases h) (by intro h; cases h), h2],
      Or.inl ⟨h1, ?_, sinkRest_congr (fun s => hfr (.sink s) (by intro h; cases h) (by intro h; cases h)) h3⟩⟩
    rw [← h1]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [h1]; exact fun h => by cases hinj h)
  | port v kind slot =>
    have hp : PortRestState lift μ := by simpa [ModQuietDiv, PortQuietDiv] using hq
    have hfr : ∀ u : PortV, u ≠ .ent → u ≠ .s → μ'.val (lift u) = μ.val (lift u) :=
      fun u ha hb => blockingMove_apply_other' μ hcaller hne hneq (hdisj u) (fun h => ha (hinj h)) (by dsimp only [ModV.ent]; rw [hp .ent]; exact fun h => hb (hinj h))
    refine ⟨blockingMove_apply_right μ hne hneq, Or.inr ⟨by rw [hfr .d (by intro h; cases h) (by intro h; cases h), hp .d]; rfl, .sSing,
      ⟨by dsimp only [τ', ModV.ent]; rw [hp .ent]; rfl, ?_, by rw [hfr .x (by intro h; cases h) (by intro h; cases h), hp .x]; rfl, by rw [hfr .h (by intro h; cases h) (by intro h; cases h), hp .h]; rfl,
        by rw [hfr .e (by intro h; cases h) (by intro h; cases h), hp .e]; rfl,
        ⟨by rw [hfr (.tin .d) (by intro h; cases h) (by intro h; cases h), hp (.tin .d)]; rfl, by rw [hfr (.tin .b) (by intro h; cases h) (by intro h; cases h), hp (.tin .b)]; rfl⟩,
        ⟨by rw [hfr (.tq .d) (by intro h; cases h) (by intro h; cases h), hp (.tq .d)]; rfl, by rw [hfr (.tq .b) (by intro h; cases h) (by intro h; cases h), hp (.tq .b)]; rfl⟩⟩,
      by cases kind <;> simp [PortCoreSem], rfl, fun _ => rfl⟩⟩
    have hps : μ.val (lift PortV.ent) = lift PortV.s := hp .ent
    rw [← hps]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [hps]; exact fun h => by cases hinj h)
  | seq2 m0 m1 =>
    rcases hq with ⟨h1, h2, h3, hm0, hm1⟩
    have hfr : ∀ u : ModV (.seq2 m0 m1), u ≠ .inl .ent → u ≠ .inl .p0 → μ'.val (lift u) = μ.val (lift u) :=
      fun u ha hb => blockingMove_apply_other' μ hcaller hne hneq (hdisj u) (fun h => ha (hinj h)) (by dsimp only [ModV.ent]; rw [h1]; exact fun h => hb (hinj h))
    refine ⟨blockingMove_apply_right μ hne hneq, Or.inl ⟨rfl, rfl, rfl, h1, ?_,
      by rw [hfr (.inl .m0) (by intro h; cases h) (by intro h; cases h), h2], by rw [hfr (.inl .m1) (by intro h; cases h) (by intro h; cases h), h3],
      modQuietDiv_congr m0 (fun z => hfr (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hm0),
      modQuietDiv_congr m1 (fun z => hfr (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hm1)⟩⟩
    dsimp only; rw [← h1]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [h1]; exact fun h => by cases hinj h)
  | choice m0 m1 =>
    rcases hq with ⟨h1, h2, hm0, hm1⟩
    have hfr : ∀ u : ModV (.choice m0 m1), u ≠ .inl .ent → u ≠ .inl .inp → μ'.val (lift u) = μ.val (lift u) :=
      fun u ha hb => blockingMove_apply_other' μ hcaller hne hneq (hdisj u) (fun h => ha (hinj h)) (by dsimp only [ModV.ent]; rw [h1]; exact fun h => hb (hinj h))
    refine ⟨blockingMove_apply_right μ hne hneq, Or.inl ⟨rfl, rfl, rfl, h1, ?_,
      by rw [hfr (.inl .m) (by intro h; cases h) (by intro h; cases h), h2],
      modQuietDiv_congr m0 (fun z => hfr (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hm0),
      modQuietDiv_congr m1 (fun z => hfr (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hm1)⟩⟩
    dsimp only; rw [← h1]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [h1]; exact fun h => by cases hinj h)
  | forallVar v s0 s1 body =>
    rcases hq with ⟨ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, hbody, hp0, hp1, hp2, hp3⟩
    have hfr : ∀ u : ModV (.forallVar v s0 s1 body), u ≠ .inl .ent → u ≠ .inl (.p 0) → μ'.val (lift u) = μ.val (lift u) :=
      fun u hb hc => blockingMove_apply_other' μ hcaller hne hneq (hdisj u) (fun h => hb (hinj h)) (by dsimp only [ModV.ent]; rw [h1]; exact fun h => hc (hinj h))
    refine ⟨blockingMove_apply_right μ hne hneq, ha, Or.inl ⟨rfl, rfl, rfl, h1, ?_,
      ⟨by rw [hfr (.inl .de) (by intro h; cases h) (by intro h; cases h), h6], by rw [hfr (.inl .mbt) (by intro h; cases h) (by intro h; cases h), h7],
        by rw [hfr (.inl .mb0) (by intro h; cases h) (by intro h; cases h), h8], by rw [hfr (.inl .mb1) (by intro h; cases h) (by intro h; cases h), h9]⟩,
      by rw [hfr (.inl (.m 0)) (by intro h; cases h) (by intro h; cases h), h2], by rw [hfr (.inl (.m 1)) (by intro h; cases h) (by intro h; cases h), h3],
      by rw [hfr (.inl (.m 2)) (by intro h; cases h) (by intro h; cases h), h4], by rw [hfr (.inl (.m 3)) (by intro h; cases h) (by intro h; cases h), h5],
      modQuietDiv_congr body (fun z => hfr (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ body hbody),
      portQuietDiv_congr (fun pv => hfr (.inr (.inr (0, pv))) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hp0),
      portQuietDiv_congr (fun pv => hfr (.inr (.inr (1, pv))) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hp1),
      portQuietDiv_congr (fun pv => hfr (.inr (.inr (2, pv))) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hp2),
      portQuietDiv_congr (fun pv => hfr (.inr (.inr (3, pv))) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hp3)⟩⟩
    dsimp only; rw [← h1]; exact blockingMove_apply_old μ hcaller hne hneq (by dsimp only [ModV.ent]; rw [h1]; exact fun h => by cases hinj h)

theorem modReturned_startUnwind {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ μ' : Matching (QBFV Φ k)}
    (hr : ModReturned Φ k M caller ret lift a_in a μ)
    (hent : μ'.val (lift (ModV.ent M)) = lift (ModV.ent M))
    (hother : ∀ u, u ≠ ModV.ent M → μ'.val (lift u) = μ.val (lift u)) :
    ModUnwind Φ k M ret lift none a_in a none (lift (ModV.ent M)) μ' := by
  cases M with
  | noop =>
    rcases hr with ⟨hs, _, hout⟩
    exact ⟨rfl, rfl, hs, rfl, hent, by rw [hother NoopV.out (by intro h; cases h), hout]⟩
  | fail => exact False.elim hr
  | port v kind slot =>
    rcases hr with ⟨hs, _, hout, hd, hq, hx, hh, htin, htq⟩
    refine ⟨by cases kind <;> exact hs, by rw [hother PortV.out (by intro h; cases h), hout], Or.inl ⟨rfl, rfl, rfl, hent,
      by rw [hother PortV.d (by intro h; cases h), hd], by rw [hother PortV.q (by intro h; cases h), hq],
      by rw [hother PortV.x (by intro h; cases h), hx], by rw [hother PortV.h (by intro h; cases h), hh],
      sinkRest_congr (fun s => hother (PortV.tin s) (by intro h; cases h)) htin,
      sinkRest_congr (fun s => hother (PortV.tq s) (by intro h; cases h)) htq⟩⟩
  | seq2 m0 m1 =>
    rcases hr with ⟨hs, _, hp2, hm0, hm1, hq0, hq1⟩
    refine ⟨rfl, rfl, hs, by rw [hother (.inl .p2) (by intro h; cases h), hp2],
      modQuietDiv_congr m0 (fun z => hother (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
      modQuietDiv_congr m1 (fun z => hother (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
      Or.inl ⟨rfl, hent, by rw [hother (.inl .m0) (by intro h; cases h), hm0], by rw [hother (.inl .m1) (by intro h; cases h), hm1]⟩⟩
  | choice m0 m1 =>
    rcases hr with ⟨hs, _, hout, hinp, hq0, hq1⟩
    refine ⟨rfl, rfl, hs, by rw [hother (.inl .out) (by intro h; cases h), hout],
      modQuietDiv_congr m0 (fun z => hother (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
      modQuietDiv_congr m1 (fun z => hother (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
      Or.inl ⟨rfl, hent, by rw [hother (.inl .inp) (by intro h; cases h), hinp]⟩⟩
  | forallVar v s0 s1 body =>
    rcases hr with ⟨hs, ha, _, hp4, hm0, hm1, hm2, hm3, hde, hmbt, hmb0, hmb1, hbody, hp0, hp1, hp2, hp3⟩
    refine ⟨rfl, rfl, hs, ha, by rw [hother (.inl (.p 4)) (by intro h; cases h), hp4],
      ⟨by rw [hother (.inl .de) (by intro h; cases h), hde], by rw [hother (.inl .mbt) (by intro h; cases h), hmbt],
        by rw [hother (.inl .mb0) (by intro h; cases h), hmb0], by rw [hother (.inl .mb1) (by intro h; cases h), hmb1]⟩,
      modQuietDiv_congr body (fun z => hother (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ body hbody),
      portRestState_congr (fun pv => hother (.inr (.inr (0, pv))) (by intro h; cases h)) hp0,
      portRestState_congr (fun pv => hother (.inr (.inr (1, pv))) (by intro h; cases h)) hp1,
      portRestState_congr (fun pv => hother (.inr (.inr (2, pv))) (by intro h; cases h)) hp2,
      portRestState_congr (fun pv => hother (.inr (.inr (3, pv))) (by intro h; cases h)) hp3,
      Or.inl ⟨rfl, hent, by rw [hother (.inl (.m 0)) (by intro h; cases h), hm0], by rw [hother (.inl (.m 1)) (by intro h; cases h), hm1],
        by rw [hother (.inl (.m 2)) (by intro h; cases h), hm2], by rw [hother (.inl (.m 3)) (by intro h; cases h), hm3]⟩⟩

/-- Structural embedding data for a submodule `M` inside `compileProg Φ`. -/
structure ModEmb (Φ : QBF) (k : ℕ) (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (emb : ModV M → ModV (compileProg Φ)) : Prop where
  hinj : Function.Injective emb
  hpref : ∀ u, qbfPref Φ k (.inl (.mod (emb u))) =
    modPref Φ k M caller ret (fun z => .inl (.mod (emb z))) u
  hport : ∀ v kind slot f, findPort M v kind slot = some f →
    findPort (compileProg Φ) v kind slot = some (emb ∘ f)
  hsub : ∀ v kind slot g, findPort (compileProg Φ) v kind slot = some g →
    (∃ f, findPort M v kind slot = some f ∧ g = emb ∘ f) ∨
    (∀ u pv, emb u ≠ g pv)
  hcount : ∀ v kind slot, portCount M v kind slot ≤ 1
  hcaller : ∀ u, (.inl (.mod (emb u)) : QBFV Φ k) ≠ caller
  hret : ∀ u, (.inl (.mod (emb u)) : QBFV Φ k) ≠ ret
  hwf : ProgWellFormed Φ M

theorem modEmb_compileProg (Φ : QBF) (k : ℕ) :
    ModEmb Φ k (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr)) id where
  hinj := Function.injective_id
  hpref := fun _ => rfl
  hport := fun _ _ _ _ h => h
  hsub := fun _ _ _ g h => Or.inl ⟨g, h, rfl⟩
  hcount := portCount_compileProg_le_one Φ
  hcaller := fun _ h => by cases h
  hret := fun _ h => by cases h
  hwf := progWellFormed_compileProg Φ

theorem modEmb_seq0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.seq2 m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.seq2 m0 m1) caller ret emb) :
    ModEmb Φ k m0 (.inl (.mod (emb (.inl .p0)))) (.inl (.mod (emb (.inl .p1))))
      (fun z => emb (.inr (.inl z))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inl u))
  hport := fun v kind slot f hf => by
    have h := E.hport v kind slot (fun p => .inr (.inl (f p))) (by simp [findPort, hf])
    exact h
  hsub := fun v kind slot g hg => by
    rcases E.hsub v kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      cases hf0 : findPort m0 v kind slot with
      | some f0 =>
        rw [hf0] at hf; injection hf with hf; subst hf
        exact Or.inl ⟨f0, rfl, rfl⟩
      | none =>
        rw [hf0] at hf
        cases hf1 : findPort m1 v kind slot with
        | none => rw [hf1] at hf; cases hf
        | some f1 =>
          rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inl u)) pv
  hcount := fun v kind slot => by have := E.hcount v kind slot; simp [portCount] at this; omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.1

theorem modEmb_seq1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.seq2 m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.seq2 m0 m1) caller ret emb) :
    ModEmb Φ k m1 (.inl (.mod (emb (.inl .p1)))) (.inl (.mod (emb (.inl .p2))))
      (fun z => emb (.inr (.inr z))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr u))
  hport := fun v kind slot f hf => by
    have hc0 : portCount m0 v kind slot = 0 := by
      have hle := E.hcount v kind slot
      have h1 : portCount m1 v kind slot ≠ 0 := by
        intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
      simp [portCount] at hle; omega
    have hn0 : findPort m0 v kind slot = none := (findPort_eq_none_iff m0 v kind slot).mpr hc0
    exact E.hport v kind slot (fun p => .inr (.inr (f p))) (by simp [findPort, hn0, hf])
  hsub := fun v kind slot g hg => by
    rcases E.hsub v kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      cases hf0 : findPort m0 v kind slot with
      | some f0 =>
        rw [hf0] at hf; injection hf with hf; subst hf
        exact Or.inr fun u pv h => by cases E.hinj h
      | none =>
        rw [hf0] at hf
        cases hf1 : findPort m1 v kind slot with
        | none => rw [hf1] at hf; cases hf
        | some f1 =>
          rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inl ⟨f1, rfl, rfl⟩
    · exact Or.inr fun u pv => hdisj (.inr (.inr u)) pv
  hcount := fun v kind slot => by have := E.hcount v kind slot; simp [portCount] at this; omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.2

theorem modEmb_choice0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.choice m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.choice m0 m1) caller ret emb) :
    ModEmb Φ k m0 (.inl (.mod (emb (.inl .inp)))) (.inl (.mod (emb (.inl .out))))
      (fun z => emb (.inr (.inl z))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inl u))
  hport := fun v kind slot f hf =>
    E.hport v kind slot (fun p => .inr (.inl (f p))) (by simp [findPort, hf])
  hsub := fun v kind slot g hg => by
    rcases E.hsub v kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      cases hf0 : findPort m0 v kind slot with
      | some f0 =>
        rw [hf0] at hf; injection hf with hf; subst hf
        exact Or.inl ⟨f0, rfl, rfl⟩
      | none =>
        rw [hf0] at hf
        cases hf1 : findPort m1 v kind slot with
        | none => rw [hf1] at hf; cases hf
        | some f1 =>
          rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inl u)) pv
  hcount := fun v kind slot => by have := E.hcount v kind slot; simp [portCount] at this; omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.1

theorem modEmb_choice1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.choice m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.choice m0 m1) caller ret emb) :
    ModEmb Φ k m1 (.inl (.mod (emb (.inl .inp)))) (.inl (.mod (emb (.inl .out))))
      (fun z => emb (.inr (.inr z))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr u))
  hport := fun v kind slot f hf => by
    have hc0 : portCount m0 v kind slot = 0 := by
      have hle := E.hcount v kind slot
      have h1 : portCount m1 v kind slot ≠ 0 := by
        intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
      simp [portCount] at hle; omega
    have hn0 : findPort m0 v kind slot = none := (findPort_eq_none_iff m0 v kind slot).mpr hc0
    exact E.hport v kind slot (fun p => .inr (.inr (f p))) (by simp [findPort, hn0, hf])
  hsub := fun v kind slot g hg => by
    rcases E.hsub v kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      cases hf0 : findPort m0 v kind slot with
      | some f0 =>
        rw [hf0] at hf; injection hf with hf; subst hf
        exact Or.inr fun u pv h => by cases E.hinj h
      | none =>
        rw [hf0] at hf
        cases hf1 : findPort m1 v kind slot with
        | none => rw [hf1] at hf; cases hf
        | some f1 =>
          rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inl ⟨f1, rfl, rfl⟩
    · exact Or.inr fun u pv => hdisj (.inr (.inr u)) pv
  hcount := fun v kind slot => by have := E.hcount v kind slot; simp [portCount] at this; omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.2

theorem modEmb_forallBody {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb) :
    ModEmb Φ k body (.inl (.mod (emb (.inl .di)))) (.inl (.mod (emb (.inl .be))))
      (fun z => emb (.inr (.inl z))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inl u))
  hport := fun v' kind slot f hf => by
    have h1 : 1 ≤ portCount body v' kind slot := Nat.pos_of_ne_zero fun h0 => by
      rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
    have hle := E.hcount v' kind slot; simp only [portCount] at hle
    have h0a : ¬(v = v' ∧ kind = .r0 ∧ slot = s0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle; omega
    have h0b : ¬(v = v' ∧ kind = .r1 ∧ slot = s1) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle; omega
    have h0c : ¬(v = v' ∧ kind = .f01 ∧ slot = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle; omega
    have h0d : ¬(v = v' ∧ kind = .f10 ∧ slot = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle; omega
    exact E.hport v' kind slot (fun p => .inr (.inl (f p))) (by simp [findPort, h0a, h0b, h0c, h0d, hf])
  hsub := fun v' kind slot g hg => by
    rcases E.hsub v' kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      split_ifs at hf with h1 h2 h3 h4
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · cases hfb : findPort body v' kind slot with
        | none => rw [hfb] at hf; cases hf
        | some fb =>
          rw [hfb] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inl ⟨fb, rfl, rfl⟩
    · exact Or.inr fun u pv => hdisj (.inr (.inl u)) pv
  hcount := fun v' kind slot => by have := E.hcount v' kind slot; simp [portCount] at this; omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.2.2.2
theorem modEmb_forallPort0 {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb) :
    ModEmb Φ k (.port v .r0 s0) (.inl (.mod (emb (.inl .be)))) (.inl (.mod (emb (.inl .o0))))
      (fun pv => emb (.inr (.inr (⟨0, by decide⟩, pv)))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr (⟨0, by decide⟩, u)))
  hport := fun v' kind slot f hf => by
    simp only [findPort] at hf
    split_ifs at hf with h
    injection hf with hf; subst hf; rcases h with ⟨rfl, rfl, rfl⟩
    exact E.hport v .r0 s0 (fun p => .inr (.inr (⟨0, by decide⟩, p))) (by simp [findPort])
  hsub := fun v' kind slot g hg => by
    rcases E.hsub v' kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      split_ifs at hf with h1 h2 h3 h4
      · injection hf with hf; subst hf; rcases h1 with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨id, by simp [findPort], rfl⟩
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · cases hfb : findPort body v' kind slot with
        | none => rw [hfb] at hf; cases hf
        | some fb =>
          rw [hfb] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inr (⟨0, by decide⟩, u))) pv
  hcount := fun v' kind slot => by simp [portCount]; split_ifs <;> omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.1

theorem modEmb_forallPort1 {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb) :
    ModEmb Φ k (.port v .r1 s1) (.inl (.mod (emb (.inl .be)))) (.inl (.mod (emb (.inl .o1))))
      (fun pv => emb (.inr (.inr (⟨1, by decide⟩, pv)))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr (⟨1, by decide⟩, u)))
  hport := fun v' kind slot f hf => by
    simp only [findPort] at hf
    split_ifs at hf with h
    injection hf with hf; subst hf; rcases h with ⟨rfl, rfl, rfl⟩
    exact E.hport v .r1 s1 (fun p => .inr (.inr (⟨1, by decide⟩, p))) (by simp [findPort])
  hsub := fun v' kind slot g hg => by
    rcases E.hsub v' kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      split_ifs at hf with h1 h2 h3 h4
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; rcases h2 with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨id, by simp [findPort], rfl⟩
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · cases hfb : findPort body v' kind slot with
        | none => rw [hfb] at hf; cases hf
        | some fb =>
          rw [hfb] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inr (⟨1, by decide⟩, u))) pv
  hcount := fun v' kind slot => by simp [portCount]; split_ifs <;> omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := E.hwf.2.1

theorem modEmb_forallPort2 {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb) :
    ModEmb Φ k (.port v .f01 0) (.inl (.mod (emb (.inl (.p 1))))) (.inl (.mod (emb (.inl (.p 2)))))
      (fun pv => emb (.inr (.inr (⟨2, by decide⟩, pv)))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr (⟨2, by decide⟩, u)))
  hport := fun v' kind slot f hf => by
    simp only [findPort] at hf
    split_ifs at hf with h
    injection hf with hf; subst hf; rcases h with ⟨rfl, rfl, rfl⟩
    exact E.hport v .f01 0 (fun p => .inr (.inr (⟨2, by decide⟩, p))) (by simp [findPort])
  hsub := fun v' kind slot g hg => by
    rcases E.hsub v' kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      split_ifs at hf with h1 h2 h3 h4
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; rcases h3 with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨id, by simp [findPort], rfl⟩
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · cases hfb : findPort body v' kind slot with
        | none => rw [hfb] at hf; cases hf
        | some fb =>
          rw [hfb] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inr (⟨2, by decide⟩, u))) pv
  hcount := fun v' kind slot => by simp [portCount]; split_ifs <;> omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := rfl

theorem modEmb_forallPort3 {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb) :
    ModEmb Φ k (.port v .f10 0) (.inl (.mod (emb (.inl (.p 3))))) (.inl (.mod (emb (.inl (.p 4)))))
      (fun pv => emb (.inr (.inr (⟨3, by decide⟩, pv)))) where
  hinj := fun _ _ h => by cases E.hinj h; rfl
  hpref := fun u => E.hpref (.inr (.inr (⟨3, by decide⟩, u)))
  hport := fun v' kind slot f hf => by
    simp only [findPort] at hf
    split_ifs at hf with h
    injection hf with hf; subst hf; rcases h with ⟨rfl, rfl, rfl⟩
    exact E.hport v .f10 0 (fun p => .inr (.inr (⟨3, by decide⟩, p))) (by simp [findPort])
  hsub := fun v' kind slot g hg => by
    rcases E.hsub v' kind slot g hg with ⟨f, hf, rfl⟩ | hdisj
    · simp only [findPort] at hf
      split_ifs at hf with h1 h2 h3 h4
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; exact Or.inr fun u pv h => by cases E.hinj h
      · injection hf with hf; subst hf; rcases h4 with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨id, by simp [findPort], rfl⟩
      · cases hfb : findPort body v' kind slot with
        | none => rw [hfb] at hf; cases hf
        | some fb =>
          rw [hfb] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
          exact Or.inr fun u pv h => by cases E.hinj h
    · exact Or.inr fun u pv => hdisj (.inr (.inr (⟨3, by decide⟩, u))) pv
  hcount := fun v' kind slot => by simp [portCount]; split_ifs <;> omega
  hcaller := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hret := fun u h => by injection h with h; injection h with h; cases E.hinj h
  hwf := rfl

theorem modQuietDiv_iff_of_count_zero {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {dpid : PortId Φ} {a : Fin Φ.qprefix.length → Bool}
    {τ τ' : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (h0 : portCount M dpid.v dpid.kind dpid.slot = 0) :
    ModQuietDiv Φ k M lift (some dpid) a τ μ ↔ ModQuietDiv Φ k M lift none a τ' μ := by
  induction M generalizing τ τ' with
  | noop => rfl
  | fail => rfl
  | port v kind slot =>
    simp only [portCount] at h0
    have hne : dpid ≠ ⟨v, kind, slot⟩ := by
      intro h; cases h; simp at h0
    simp [ModQuietDiv, PortQuietDiv, hne]
  | seq2 m0 m1 ih0 ih1 =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    simp only [ModQuietDiv]; rw [ih0 (τ := τ) (τ' := τ') h0.1, ih1 (τ := τ) (τ' := τ') h0.2]
  | choice m0 m1 ih0 ih1 =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    simp only [ModQuietDiv]; rw [ih0 (τ := τ) (τ' := τ') h0.1, ih1 (τ := τ) (τ' := τ') h0.2]
  | forallVar v s0 s1 body ih =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    have hne0 : dpid ≠ ⟨v, .r0, s0⟩ := by intro h; cases h; simp at h0
    have hne1 : dpid ≠ ⟨v, .r1, s1⟩ := by intro h; cases h; simp at h0
    have hne2 : dpid ≠ ⟨v, .f01, 0⟩ := by intro h; cases h; simp at h0
    have hne3 : dpid ≠ ⟨v, .f10, 0⟩ := by intro h; cases h; simp at h0
    simp only [ModQuietDiv, PortQuietDiv, hne0, hne1, hne2, hne3, Option.some.injEq, reduceCtorEq, ite_false]
    rw [ih (τ := τ) (τ' := τ') h0.2]
theorem modQuietDiv_congr_zero {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {dpid : PortId Φ} {a : Fin Φ.qprefix.length → Bool}
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (h0 : portCount M dpid.v dpid.kind dpid.slot = 0)
    (hfr : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hq : ModQuietDiv Φ k M lift (some dpid) a τ μ) :
    ModQuietDiv Φ k M lift (some dpid) a τ' μ' :=
  (modQuietDiv_iff_of_count_zero M (τ := τ') (τ' := τ) h0).mpr
    (modQuietDiv_congr M hfr ((modQuietDiv_iff_of_count_zero M (τ := τ) (τ' := τ) h0).mp hq))

theorem modQuietDiv_div_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {dpid : PortId Φ} {a : Fin Φ.qprefix.length → Bool}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hq : ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) (some dpid) a τ μ)
    (hcnt : portCount M dpid.v dpid.kind dpid.slot ≠ 0)
    (hτ : μ.val τ = τ) (hne : τ ≠ w) (hneq : μ.val τ ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ) :
    ∃ τ', ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) (some dpid) a τ' (blockingMove μ hne hneq) ∧
      ∀ z, (∀ u, z ≠ .inl (.mod (emb u))) → (blockingMove μ hne hneq).val z = μ.val z := by
  induction M generalizing caller ret with
  | noop => simp [portCount] at hcnt
  | fail => simp [portCount] at hcnt
  | port v kind slot =>
    simp only [portCount] at hcnt
    have heq : dpid = ⟨v, kind, slot⟩ := by
      split_ifs at hcnt with h
      · cases dpid; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · exact (hcnt rfl).elim
    subst heq
    have hpd : PortDiv (fun z => .inl (.mod (emb z))) (portTu Φ k v kind slot) τ μ := by
      simpa [ModQuietDiv, PortQuietDiv] using hq
    obtain ⟨τ', hpd', hfr⟩ := portDiv_step hk
      (fun _ _ h => E.hinj (by injection h with h; injection h))
      (fun u => E.hpref u) hpad hpd hτ hne hneq h1 h2
    exact ⟨τ', by simpa [ModQuietDiv, PortQuietDiv] using hpd', hfr⟩
  | seq2 m0 m1 ih0 ih1 =>
    rcases hq with ⟨h_ent, h_m0, h_m1, hm0, hm1⟩
    have hle := E.hcount dpid.v dpid.kind dpid.slot
    simp only [portCount] at hcnt hle
    by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
    · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
      obtain ⟨τ', hm1', hfr⟩ := ih1 (modEmb_seq1 E) hm1 hc1
      have hfr_out : ∀ z, (∀ u, z ≠ .inl (.mod (emb u))) → (blockingMove μ hne hneq).val z = μ.val z :=
        fun z hz => hfr z fun u => hz (.inr (.inr u))
      have hfr0 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl u))))) = μ.val (.inl (.mod (emb (.inr (.inl u))))) :=
        fun u => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      have hfrL : ∀ s : SeqV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
        fun s => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      exact ⟨τ', ⟨by rw [hfrL .ent, h_ent], by rw [hfrL .m0, h_m0], by rw [hfrL .m1, h_m1],
        modQuietDiv_congr_zero m0 hc0 hfr0 hm0, hm1'⟩, hfr_out⟩
    · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
      obtain ⟨τ', hm0', hfr⟩ := ih0 (modEmb_seq0 E) hm0 hc0
      have hfr_out : ∀ z, (∀ u, z ≠ .inl (.mod (emb u))) → (blockingMove μ hne hneq).val z = μ.val z :=
        fun z hz => hfr z fun u => hz (.inr (.inl u))
      have hfr1 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr u))))) = μ.val (.inl (.mod (emb (.inr (.inr u))))) :=
        fun u => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      have hfrL : ∀ s : SeqV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
        fun s => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      exact ⟨τ', ⟨by rw [hfrL .ent, h_ent], by rw [hfrL .m0, h_m0], by rw [hfrL .m1, h_m1],
        hm0', modQuietDiv_congr_zero m1 hc1 hfr1 hm1⟩, hfr_out⟩
  | choice m0 m1 ih0 ih1 =>
    rcases hq with ⟨h_ent, h_m, hm0, hm1⟩
    have hle := E.hcount dpid.v dpid.kind dpid.slot
    simp only [portCount] at hcnt hle
    by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
    · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
      obtain ⟨τ', hm1', hfr⟩ := ih1 (modEmb_choice1 E) hm1 hc1
      have hfr_out : ∀ z, (∀ u, z ≠ .inl (.mod (emb u))) → (blockingMove μ hne hneq).val z = μ.val z :=
        fun z hz => hfr z fun u => hz (.inr (.inr u))
      have hfr0 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl u))))) = μ.val (.inl (.mod (emb (.inr (.inl u))))) :=
        fun u => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      have hfrL : ∀ c : ChoiceV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
        fun c => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      exact ⟨τ', ⟨by rw [hfrL .ent, h_ent], by rw [hfrL .m, h_m],
        modQuietDiv_congr_zero m0 hc0 hfr0 hm0, hm1'⟩, hfr_out⟩
    · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
      obtain ⟨τ', hm0', hfr⟩ := ih0 (modEmb_choice0 E) hm0 hc0
      have hfr_out : ∀ z, (∀ u, z ≠ .inl (.mod (emb u))) → (blockingMove μ hne hneq).val z = μ.val z :=
        fun z hz => hfr z fun u => hz (.inr (.inl u))
      have hfr1 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr u))))) = μ.val (.inl (.mod (emb (.inr (.inr u))))) :=
        fun u => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      have hfrL : ∀ c : ChoiceV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
        fun c => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
      exact ⟨τ', ⟨by rw [hfrL .ent, h_ent], by rw [hfrL .m, h_m],
        hm0', modQuietDiv_congr_zero m1 hc1 hfr1 hm1⟩, hfr_out⟩
  | forallVar v s0 s1 body ih =>
    rcases hq with ⟨hav, h1', h2', h3', h4', h5', h6', h7', h8', h9', hbody, hp0, hp1, hp2, hp3⟩
    have hle := E.hcount dpid.v dpid.kind dpid.slot
    simp only [portCount] at hcnt hle
    by_cases h0 : dpid = ⟨v, .r0, s0⟩
    · subst h0
      have hne1 : (⟨v, .r0, s0⟩ : PortId Φ) ≠ ⟨v, .r1, s1⟩ := by intro h; cases h
      have hne2 : (⟨v, .r0, s0⟩ : PortId Φ) ≠ ⟨v, .f01, 0⟩ := by intro h; cases h
      have hne3 : (⟨v, .r0, s0⟩ : PortId Φ) ≠ ⟨v, .f10, 0⟩ := by intro h; cases h
      have hcb : portCount body v .r0 s0 = 0 := by simp at hle; omega
      have hpd : PortDiv (fun pv => .inl (.mod (emb (.inr (.inr (0, pv)))))) (portTu Φ k v .r0 s0) τ μ := by
        simpa [PortQuietDiv] using hp0
      obtain ⟨τ', hpd', hfr⟩ := portDiv_step hk
        (fun _ _ h => (modEmb_forallPort0 E).hinj (by injection h with h; injection h))
        (fun u => (modEmb_forallPort0 E).hpref u) hpad hpd hτ hne hneq h1 h2
      have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
        fun f => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
      have hfrB : ∀ z, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl z))))) = μ.val (.inl (.mod (emb (.inr (.inl z))))) :=
        fun z => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
      have hfrP : ∀ (i : Fin 4), i ≠ 0 → ∀ pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
        fun i hi pv => hfr _ fun pv' h => by injection h with h; injection h with h; have := E.hinj h; cases this; exact hi rfl
      refine ⟨τ', ⟨hav, by rw [hfrL .ent, h1'], by rw [hfrL (.m 0), h2'], by rw [hfrL (.m 1), h3'],
        by rw [hfrL (.m 2), h4'], by rw [hfrL (.m 3), h5'], by rw [hfrL .de, h6'], by rw [hfrL .mbt, h7'],
        by rw [hfrL .mb0, h8'], by rw [hfrL .mb1, h9'],
        modQuietDiv_congr_zero body hcb hfrB hbody,
        by simpa [PortQuietDiv] using hpd',
        by simp only [PortQuietDiv, Option.some.injEq, hne1, ite_false] at hp1 ⊢; exact portRestState_congr (hfrP 1 (by decide)) hp1,
        by simp only [PortQuietDiv, Option.some.injEq, hne2, ite_false] at hp2 ⊢; exact portRestState_congr (hfrP 2 (by decide)) hp2,
        by simp only [PortQuietDiv, Option.some.injEq, hne3, ite_false] at hp3 ⊢; exact portRestState_congr (hfrP 3 (by decide)) hp3⟩,
        fun z hz => hfr z fun pv => hz (.inr (.inr (0, pv)))⟩
    · by_cases h1p : dpid = ⟨v, .r1, s1⟩
      · subst h1p
        have hne0 : (⟨v, .r1, s1⟩ : PortId Φ) ≠ ⟨v, .r0, s0⟩ := by intro h; cases h
        have hne2 : (⟨v, .r1, s1⟩ : PortId Φ) ≠ ⟨v, .f01, 0⟩ := by intro h; cases h
        have hne3 : (⟨v, .r1, s1⟩ : PortId Φ) ≠ ⟨v, .f10, 0⟩ := by intro h; cases h
        have hcb : portCount body v .r1 s1 = 0 := by simp at hle; omega
        have hpd : PortDiv (fun pv => .inl (.mod (emb (.inr (.inr (1, pv)))))) (portTu Φ k v .r1 s1) τ μ := by
          simpa [PortQuietDiv] using hp1
        obtain ⟨τ', hpd', hfr⟩ := portDiv_step hk
          (fun _ _ h => (modEmb_forallPort1 E).hinj (by injection h with h; injection h))
          (fun u => (modEmb_forallPort1 E).hpref u) hpad hpd hτ hne hneq h1 h2
        have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
          fun f => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
        have hfrB : ∀ z, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl z))))) = μ.val (.inl (.mod (emb (.inr (.inl z))))) :=
          fun z => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
        have hfrP : ∀ (i : Fin 4), i ≠ 1 → ∀ pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
          fun i hi pv => hfr _ fun pv' h => by injection h with h; injection h with h; have := E.hinj h; cases this; exact hi rfl
        refine ⟨τ', ⟨hav, by rw [hfrL .ent, h1'], by rw [hfrL (.m 0), h2'], by rw [hfrL (.m 1), h3'],
          by rw [hfrL (.m 2), h4'], by rw [hfrL (.m 3), h5'], by rw [hfrL .de, h6'], by rw [hfrL .mbt, h7'],
          by rw [hfrL .mb0, h8'], by rw [hfrL .mb1, h9'],
          modQuietDiv_congr_zero body hcb hfrB hbody,
          by simp only [PortQuietDiv, Option.some.injEq, hne0, ite_false] at hp0 ⊢; exact portRestState_congr (hfrP 0 (by decide)) hp0,
          by simpa [PortQuietDiv] using hpd',
          by simp only [PortQuietDiv, Option.some.injEq, hne2, ite_false] at hp2 ⊢; exact portRestState_congr (hfrP 2 (by decide)) hp2,
          by simp only [PortQuietDiv, Option.some.injEq, hne3, ite_false] at hp3 ⊢; exact portRestState_congr (hfrP 3 (by decide)) hp3⟩,
          fun z hz => hfr z fun pv => hz (.inr (.inr (1, pv)))⟩
      · by_cases h2p : dpid = ⟨v, .f01, 0⟩
        · subst h2p
          have hne0 : (⟨v, .f01, 0⟩ : PortId Φ) ≠ ⟨v, .r0, s0⟩ := by intro h; cases h
          have hne1 : (⟨v, .f01, 0⟩ : PortId Φ) ≠ ⟨v, .r1, s1⟩ := by intro h; cases h
          have hne3 : (⟨v, .f01, 0⟩ : PortId Φ) ≠ ⟨v, .f10, 0⟩ := by intro h; cases h
          have hcb : portCount body v .f01 0 = 0 := by simp at hle; omega
          have hpd : PortDiv (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) (portTu Φ k v .f01 0) τ μ := by
            simpa [PortQuietDiv] using hp2
          obtain ⟨τ', hpd', hfr⟩ := portDiv_step hk
            (fun _ _ h => (modEmb_forallPort2 E).hinj (by injection h with h; injection h))
            (fun u => (modEmb_forallPort2 E).hpref u) hpad hpd hτ hne hneq h1 h2
          have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
            fun f => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
          have hfrB : ∀ z, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl z))))) = μ.val (.inl (.mod (emb (.inr (.inl z))))) :=
            fun z => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
          have hfrP : ∀ (i : Fin 4), i ≠ 2 → ∀ pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
            fun i hi pv => hfr _ fun pv' h => by injection h with h; injection h with h; have := E.hinj h; cases this; exact hi rfl
          refine ⟨τ', ⟨hav, by rw [hfrL .ent, h1'], by rw [hfrL (.m 0), h2'], by rw [hfrL (.m 1), h3'],
            by rw [hfrL (.m 2), h4'], by rw [hfrL (.m 3), h5'], by rw [hfrL .de, h6'], by rw [hfrL .mbt, h7'],
            by rw [hfrL .mb0, h8'], by rw [hfrL .mb1, h9'],
            modQuietDiv_congr_zero body hcb hfrB hbody,
            by simp only [PortQuietDiv, Option.some.injEq, hne0, ite_false] at hp0 ⊢; exact portRestState_congr (hfrP 0 (by decide)) hp0,
            by simp only [PortQuietDiv, Option.some.injEq, hne1, ite_false] at hp1 ⊢; exact portRestState_congr (hfrP 1 (by decide)) hp1,
            by simpa [PortQuietDiv] using hpd',
            by simp only [PortQuietDiv, Option.some.injEq, hne3, ite_false] at hp3 ⊢; exact portRestState_congr (hfrP 3 (by decide)) hp3⟩,
            fun z hz => hfr z fun pv => hz (.inr (.inr (2, pv)))⟩
        · by_cases h3p : dpid = ⟨v, .f10, 0⟩
          · subst h3p
            have hne0 : (⟨v, .f10, 0⟩ : PortId Φ) ≠ ⟨v, .r0, s0⟩ := by intro h; cases h
            have hne1 : (⟨v, .f10, 0⟩ : PortId Φ) ≠ ⟨v, .r1, s1⟩ := by intro h; cases h
            have hne2 : (⟨v, .f10, 0⟩ : PortId Φ) ≠ ⟨v, .f01, 0⟩ := by intro h; cases h
            have hcb : portCount body v .f10 0 = 0 := by simp at hle; omega
            have hpd : PortDiv (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) (portTu Φ k v .f10 0) τ μ := by
              simpa [PortQuietDiv] using hp3
            obtain ⟨τ', hpd', hfr⟩ := portDiv_step hk
              (fun _ _ h => (modEmb_forallPort3 E).hinj (by injection h with h; injection h))
              (fun u => (modEmb_forallPort3 E).hpref u) hpad hpd hτ hne hneq h1 h2
            have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
              fun f => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
            have hfrB : ∀ z, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl z))))) = μ.val (.inl (.mod (emb (.inr (.inl z))))) :=
              fun z => hfr _ fun pv h => by injection h with h; injection h with h; cases E.hinj h
            have hfrP : ∀ (i : Fin 4), i ≠ 3 → ∀ pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
              fun i hi pv => hfr _ fun pv' h => by injection h with h; injection h with h; have := E.hinj h; cases this; exact hi rfl
            refine ⟨τ', ⟨hav, by rw [hfrL .ent, h1'], by rw [hfrL (.m 0), h2'], by rw [hfrL (.m 1), h3'],
              by rw [hfrL (.m 2), h4'], by rw [hfrL (.m 3), h5'], by rw [hfrL .de, h6'], by rw [hfrL .mbt, h7'],
              by rw [hfrL .mb0, h8'], by rw [hfrL .mb1, h9'],
              modQuietDiv_congr_zero body hcb hfrB hbody,
              by simp only [PortQuietDiv, Option.some.injEq, hne0, ite_false] at hp0 ⊢; exact portRestState_congr (hfrP 0 (by decide)) hp0,
              by simp only [PortQuietDiv, Option.some.injEq, hne1, ite_false] at hp1 ⊢; exact portRestState_congr (hfrP 1 (by decide)) hp1,
              by simp only [PortQuietDiv, Option.some.injEq, hne2, ite_false] at hp2 ⊢; exact portRestState_congr (hfrP 2 (by decide)) hp2,
              by simpa [PortQuietDiv] using hpd'⟩,
              fun z hz => hfr z fun pv => hz (.inr (.inr (3, pv)))⟩
          · have hcb : portCount body dpid.v dpid.kind dpid.slot ≠ 0 := by
              have h0' : ¬(v = dpid.v ∧ dpid.kind = .r0 ∧ dpid.slot = s0) := by
                rintro ⟨hv, hk', hs'⟩; exact h0 (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; rfl)
              have h1' : ¬(v = dpid.v ∧ dpid.kind = .r1 ∧ dpid.slot = s1) := by
                rintro ⟨hv, hk', hs'⟩; exact h1p (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; rfl)
              have h2' : ¬(v = dpid.v ∧ dpid.kind = .f01 ∧ dpid.slot = 0) := by
                rintro ⟨hv, hk', hs'⟩; exact h2p (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; rfl)
              have h3' : ¬(v = dpid.v ∧ dpid.kind = .f10 ∧ dpid.slot = 0) := by
                rintro ⟨hv, hk', hs'⟩; exact h3p (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; rfl)
              simp only [h0', h1', h2', h3', ite_false, Nat.zero_add] at hcnt; exact hcnt
            obtain ⟨τ', hbody', hfr⟩ := ih (modEmb_forallBody E) hbody hcb
            have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
              fun f => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
            have hfrP : ∀ (i : Fin 4) pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
              fun i pv => hfr _ fun z h => by injection h with h; injection h with h; cases E.hinj h
            refine ⟨τ', ⟨hav, by rw [hfrL .ent, h1'], by rw [hfrL (.m 0), h2'], by rw [hfrL (.m 1), h3'],
              by rw [hfrL (.m 2), h4'], by rw [hfrL (.m 3), h5'], by rw [hfrL .de, h6'], by rw [hfrL .mbt, h7'],
              by rw [hfrL .mb0, h8'], by rw [hfrL .mb1, h9'], hbody',
              by simp only [PortQuietDiv, Option.some.injEq, h0, ite_false] at hp0 ⊢; exact portRestState_congr (hfrP 0) hp0,
              by simp only [PortQuietDiv, Option.some.injEq, h1p, ite_false] at hp1 ⊢; exact portRestState_congr (hfrP 1) hp1,
              by simp only [PortQuietDiv, Option.some.injEq, h2p, ite_false] at hp2 ⊢; exact portRestState_congr (hfrP 2) hp2,
              by simp only [PortQuietDiv, Option.some.injEq, h3p, ite_false] at hp3 ⊢; exact portRestState_congr (hfrP 3) hp3⟩,
              fun z hz => hfr z fun u => hz (.inr (.inl u))⟩
theorem portRest_enter_div {Φ : QBF} {k : ℕ}
    {lift : PortV → QBFV Φ k} (hinj : Function.Injective lift)
    {tu : QBFV Φ k} (htu_disj : ∀ pv, lift pv ≠ tu)
    {μ : Matching (QBFV Φ k)} (hp : PortRestState lift μ)
    (htu : μ.val tu = tu) (hne : tu ≠ lift .c_) (hneq : μ.val tu ≠ lift .c_) :
    PortDiv lift tu (lift .h) (blockingMove μ hne hneq) := by
  have hch : μ.val (lift .c_) = lift .h := hp .c_
  have hfr : ∀ u : PortV, u ≠ .c_ → u ≠ .h → (blockingMove μ hne hneq).val (lift u) = μ.val (lift u) :=
    fun u ha hb => blockingMove_apply_other' μ htu hne hneq (htu_disj u)
      (fun h => ha (hinj h)) (by rw [hch]; exact fun h => hb (hinj h))
  refine ⟨by rw [hfr .ent (by intro h; cases h) (by intro h; cases h), hp .ent]; rfl,
    by rw [hfr .x (by intro h; cases h) (by intro h; cases h), hp .x]; rfl,
    by rw [hfr .d (by intro h; cases h) (by intro h; cases h), hp .d]; rfl,
    blockingMove_apply_right μ hne hneq,
    ⟨by rw [hfr (.tin .d) (by intro h; cases h) (by intro h; cases h), hp (.tin .d)]; rfl,
     by rw [hfr (.tin .b) (by intro h; cases h) (by intro h; cases h), hp (.tin .b)]; rfl⟩,
    Or.inl ⟨rfl, ?_,
      by rw [hfr .e (by intro h; cases h) (by intro h; cases h), hp .e]; rfl,
      ⟨by rw [hfr (.tq .d) (by intro h; cases h) (by intro h; cases h), hp (.tq .d)]; rfl,
       by rw [hfr (.tq .b) (by intro h; cases h) (by intro h; cases h), hp (.tq .b)]; rfl⟩⟩⟩
  rw [← hch]; exact blockingMove_apply_old μ htu hne hneq (by rw [hch]; exact fun h => by cases hinj h)

theorem modQuietDiv_enter_div {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    {a : Fin Φ.qprefix.length → Bool} {τ₀ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hq : ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) none a τ₀ μ)
    (hgc : μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)))
    (htu : μ.val (portTu Φ k dpid.v dpid.kind dpid.slot) = portTu Φ k dpid.v dpid.kind dpid.slot)
    (hne : portTu Φ k dpid.v dpid.kind dpid.slot ≠ .inl (.mod (g .c_)))
    (hneq : μ.val (portTu Φ k dpid.v dpid.kind dpid.slot) ≠ .inl (.mod (g .c_))) :
    ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) (some dpid) a (.inl (.mod (g .h)))
      (blockingMove μ hne hneq) := by
  by_cases h0 : portCount M dpid.v dpid.kind dpid.slot = 0
  · have hdisj : ∀ u pv, emb u ≠ g pv := by
      rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
      · exfalso; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
      · exact hd
    have hfr : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb u))) = μ.val (.inl (.mod (emb u))) := by
      intro u
      exact blockingMove_apply_other' μ htu hne hneq
        (by unfold portTu; intro h; cases h)
        (fun h => hdisj u .c_ (by injection h with h; injection h))
        (by rw [hgc]; exact fun h => hdisj u .h (by injection h with h; injection h))
    exact (modQuietDiv_iff_of_count_zero M (τ := .inl (.mod (g .h))) (τ' := τ₀) h0).mpr
      (modQuietDiv_congr M hfr hq)
  · induction M generalizing caller ret with
    | noop => simp [portCount] at h0
    | fail => simp [portCount] at h0
    | port v kind slot =>
      simp only [portCount] at h0
      have heq : dpid = ⟨v, kind, slot⟩ := by
        split_ifs at h0 with h
        · cases dpid; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · exact (h0 rfl).elim
      subst heq
      have hge : g = emb := by
        have h1 := E.hport v kind slot id (by simp [findPort])
        rw [hg] at h1; exact Option.some.inj h1
      subst hge
      have hp : PortRestState (fun z => .inl (.mod (g z))) μ := by
        simpa [ModQuietDiv, PortQuietDiv] using hq
      have hpd := portRest_enter_div
        (fun _ _ h => E.hinj (by injection h with h; injection h))
        (fun _ h => by unfold portTu at h; cases h) hp htu hne hneq
      simpa [ModQuietDiv, PortQuietDiv] using hpd
    | seq2 m0 m1 ih0 ih1 =>
      rcases hq with ⟨h1, h2, h3, hm0, hm1⟩
      have hdisjL : ∀ s : SeqV, ∀ pv, emb (.inl s) ≠ g pv := by
        intro s pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
        · simp only [findPort] at hf
          cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
          | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
          | none =>
            rw [hf0] at hf
            cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
            | none => rw [hf1] at hf; cases hf
            | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
        · exact hd (.inl s) pv h
      have hfrL : ∀ s : SeqV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
        fun s => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
          (fun h => hdisjL s .c_ (by injection h with h; injection h))
          (by rw [hgc]; exact fun h => hdisjL s .h (by injection h with h; injection h))
      have hle := E.hcount dpid.v dpid.kind dpid.slot
      simp only [portCount] at h0 hle
      by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
        have hdisj0 : ∀ u pv, emb (.inr (.inl u)) ≠ g pv := by
          rcases (modEmb_seq0 E).hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
          · exfalso; rw [← findPort_eq_none_iff] at hc0; rw [hc0] at hf; cases hf
          · exact hd
        have hfr0 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl u))))) = μ.val (.inl (.mod (emb (.inr (.inl u))))) :=
          fun u => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
            (fun h => hdisj0 u .c_ (by injection h with h; injection h))
            (by rw [hgc]; exact fun h => hdisj0 u .h (by injection h with h; injection h))
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m0, h2], by rw [hfrL .m1, h3],
          (modQuietDiv_iff_of_count_zero m0 (τ := .inl (.mod (g .h))) (τ' := τ₀) hc0).mpr (modQuietDiv_congr m0 hfr0 hm0),
          ih1 (modEmb_seq1 E) hm1 hc1⟩
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
        have hdisj1 : ∀ u pv, emb (.inr (.inr u)) ≠ g pv := by
          rcases (modEmb_seq1 E).hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
          · exfalso; rw [← findPort_eq_none_iff] at hc1; rw [hc1] at hf; cases hf
          · exact hd
        have hfr1 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr u))))) = μ.val (.inl (.mod (emb (.inr (.inr u))))) :=
          fun u => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
            (fun h => hdisj1 u .c_ (by injection h with h; injection h))
            (by rw [hgc]; exact fun h => hdisj1 u .h (by injection h with h; injection h))
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m0, h2], by rw [hfrL .m1, h3],
          ih0 (modEmb_seq0 E) hm0 hc0,
          (modQuietDiv_iff_of_count_zero m1 (τ := .inl (.mod (g .h))) (τ' := τ₀) hc1).mpr (modQuietDiv_congr m1 hfr1 hm1)⟩
    | choice m0 m1 ih0 ih1 =>
      rcases hq with ⟨h1, h2, hm0, hm1⟩
      have hdisjL : ∀ c : ChoiceV, ∀ pv, emb (.inl c) ≠ g pv := by
        intro c pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
        · simp only [findPort] at hf
          cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
          | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
          | none =>
            rw [hf0] at hf
            cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
            | none => rw [hf1] at hf; cases hf
            | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
        · exact hd (.inl c) pv h
      have hfrL : ∀ c : ChoiceV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
        fun c => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
          (fun h => hdisjL c .c_ (by injection h with h; injection h))
          (by rw [hgc]; exact fun h => hdisjL c .h (by injection h with h; injection h))
      have hle := E.hcount dpid.v dpid.kind dpid.slot
      simp only [portCount] at h0 hle
      by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
        have hdisj0 : ∀ u pv, emb (.inr (.inl u)) ≠ g pv := by
          rcases (modEmb_choice0 E).hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
          · exfalso; rw [← findPort_eq_none_iff] at hc0; rw [hc0] at hf; cases hf
          · exact hd
        have hfr0 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl u))))) = μ.val (.inl (.mod (emb (.inr (.inl u))))) :=
          fun u => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
            (fun h => hdisj0 u .c_ (by injection h with h; injection h))
            (by rw [hgc]; exact fun h => hdisj0 u .h (by injection h with h; injection h))
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m, h2],
          (modQuietDiv_iff_of_count_zero m0 (τ := .inl (.mod (g .h))) (τ' := τ₀) hc0).mpr (modQuietDiv_congr m0 hfr0 hm0),
          ih1 (modEmb_choice1 E) hm1 hc1⟩
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
        have hdisj1 : ∀ u pv, emb (.inr (.inr u)) ≠ g pv := by
          rcases (modEmb_choice1 E).hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
          · exfalso; rw [← findPort_eq_none_iff] at hc1; rw [hc1] at hf; cases hf
          · exact hd
        have hfr1 : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr u))))) = μ.val (.inl (.mod (emb (.inr (.inr u))))) :=
          fun u => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
            (fun h => hdisj1 u .c_ (by injection h with h; injection h))
            (by rw [hgc]; exact fun h => hdisj1 u .h (by injection h with h; injection h))
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m, h2],
          ih0 (modEmb_choice0 E) hm0 hc0,
          (modQuietDiv_iff_of_count_zero m1 (τ := .inl (.mod (g .h))) (τ' := τ₀) hc1).mpr (modQuietDiv_congr m1 hfr1 hm1)⟩
    | forallVar v s0 s1 body ih =>
      rcases hq with ⟨hav, h1, h2, h3, h4, h5, h6, h7, h8, h9, hbody, hp0, hp1, hp2, hp3⟩
      have hdisjL : ∀ f : ForallV, ∀ pv, emb (.inl f) ≠ g pv := by
        intro f pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, rfl⟩ | hd
        · simp only [findPort] at hfp
          split_ifs at hfp
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · cases hfb : findPort body dpid.v dpid.kind dpid.slot with
            | none => rw [hfb] at hfp; cases hfp
            | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
        · exact hd (.inl f) pv h
      have hfrL : ∀ f : ForallV, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
        fun f => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
          (fun h => hdisjL f .c_ (by injection h with h; injection h))
          (by rw [hgc]; exact fun h => hdisjL f .h (by injection h with h; injection h))
      have hport_step : ∀ (i : Fin 4) (kd : PortKind) (sl : ℕ)
          (Ei : ModEmb Φ k (.port v kd sl)
            (if i = 0 then .inl (.mod (emb (.inl .be)))
             else if i = 1 then .inl (.mod (emb (.inl .be)))
             else if i = 2 then .inl (.mod (emb (.inl (.p 1))))
             else .inl (.mod (emb (.inl (.p 3)))))
            (if i = 0 then .inl (.mod (emb (.inl .o0)))
             else if i = 1 then .inl (.mod (emb (.inl .o1)))
             else if i = 2 then .inl (.mod (emb (.inl (.p 2))))
             else .inl (.mod (emb (.inl (.p 4)))))
            (fun pv => emb (.inr (.inr (i, pv))))),
          PortQuietDiv Φ k v kd sl (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) none τ₀ μ →
          PortQuietDiv Φ k v kd sl (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) (some dpid) (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        intro i kd sl Ei hpi
        by_cases heq : dpid = ⟨v, kd, sl⟩
        · subst heq
          have hge : g = fun pv => emb (.inr (.inr (i, pv))) := by
            have h1' := Ei.hport v kd sl id (by simp [findPort])
            rw [hg] at h1'; exact Option.some.inj h1'
          subst hge
          have hp : PortRestState (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) μ := by
            simpa [PortQuietDiv] using hpi
          have hpd := portRest_enter_div
            (fun _ _ h => Ei.hinj (by injection h with h; injection h))
            (fun _ h => by unfold portTu at h; cases h) hp htu hne hneq
          simpa [PortQuietDiv] using hpd
        · have hdisji : ∀ pv pv', emb (.inr (.inr (i, pv))) ≠ g pv' := by
            rcases Ei.hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, _⟩ | hd
            · exfalso; simp only [findPort] at hfp
              split_ifs at hfp with h
              exact heq (by cases dpid; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
            · exact hd
          have hfri : ∀ pv, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) :=
            fun pv => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
              (fun h => hdisji pv .c_ (by injection h with h; injection h))
              (by rw [hgc]; exact fun h => hdisji pv .h (by injection h with h; injection h))
          simp only [PortQuietDiv, Option.some.injEq, heq, ite_false] at hpi ⊢
          exact portRestState_congr hfri hpi
      have hbody' : ModQuietDiv Φ k body (fun z => .inl (.mod (emb (.inr (.inl z))))) (some dpid) a (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        by_cases hcb : portCount body dpid.v dpid.kind dpid.slot = 0
        · have hdisjb : ∀ u pv, emb (.inr (.inl u)) ≠ g pv := by
            rcases (modEmb_forallBody E).hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, _⟩ | hd
            · exfalso; rw [← findPort_eq_none_iff] at hcb; rw [hcb] at hfp; cases hfp
            · exact hd
          have hfrb : ∀ u, (blockingMove μ hne hneq).val (.inl (.mod (emb (.inr (.inl u))))) = μ.val (.inl (.mod (emb (.inr (.inl u))))) :=
            fun u => blockingMove_apply_other' μ htu hne hneq (by unfold portTu; intro h; cases h)
              (fun h => hdisjb u .c_ (by injection h with h; injection h))
              (by rw [hgc]; exact fun h => hdisjb u .h (by injection h with h; injection h))
          exact (modQuietDiv_iff_of_count_zero body (τ := .inl (.mod (g .h))) (τ' := τ₀) hcb).mpr
            (modQuietDiv_congr body hfrb hbody)
        · exact ih (modEmb_forallBody E) hbody hcb
      exact ⟨hav, by rw [hfrL .ent, h1], by rw [hfrL (.m 0), h2], by rw [hfrL (.m 1), h3],
        by rw [hfrL (.m 2), h4], by rw [hfrL (.m 3), h5], by rw [hfrL .de, h6], by rw [hfrL .mbt, h7],
        by rw [hfrL .mb0, h8], by rw [hfrL .mb1, h9], hbody',
        hport_step 0 .r0 s0 (by simpa using modEmb_forallPort0 E) hp0,
        hport_step 1 .r1 s1 (by simpa using modEmb_forallPort1 E) hp1,
        hport_step 2 .f01 0 (by simpa using modEmb_forallPort2 E) hp2,
        hport_step 3 .f10 0 (by simpa using modEmb_forallPort3 E) hp3⟩
theorem portQuietDiv_congr_bit {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {lift : PortV → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hdiv : (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        dpid ≠ ⟨v, kind, slot⟩)
    (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortQuietDiv Φ k v kind slot lift div₁ τ μ) :
    PortQuietDiv Φ k v kind slot lift div₂ τ' μ' := by
  rcases hdiv with ⟨rfl, rfl⟩ | ⟨dpid, hd1, hd2, hne⟩
  · exact portQuietDiv_congr h (portQuietDiv_change_τ hp)
  · have hp0 : PortRestState lift μ := by
      rcases hd1 with rfl | rfl
      · simpa [PortQuietDiv] using hp
      · simpa [PortQuietDiv, hne] using hp
    rcases hd2 with rfl | rfl
    · simpa [PortQuietDiv] using portRestState_congr h hp0
    · simpa [PortQuietDiv, hne] using portRestState_congr h hp0

theorem modQuietDiv_congr_bit {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)}
    {a : Fin Φ.qprefix.length → Bool} {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hdiv : (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        portCount M dpid.v dpid.kind dpid.slot = 0)
    (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hq : ModQuietDiv Φ k M lift div₁ a τ μ) :
    ModQuietDiv Φ k M lift div₂ a τ' μ' := by
  rcases hdiv with ⟨rfl, rfl⟩ | ⟨dpid, hd1, hd2, h0⟩
  · exact modQuietDiv_congr M h (modQuietDiv_change_τ M hq)
  · have hq0 : ModQuietDiv Φ k M lift none a τ μ := by
      rcases hd1 with rfl | rfl
      · exact hq
      · exact (modQuietDiv_iff_of_count_zero M (τ := τ) (τ' := τ) h0).mp hq
    rcases hd2 with rfl | rfl
    · exact modQuietDiv_congr M h (modQuietDiv_change_τ M hq0)
    · exact (modQuietDiv_iff_of_count_zero M (τ := τ') (τ' := τ) h0).mpr (modQuietDiv_congr M h hq0)

theorem portCoreGeom_congr_bit {Φ : QBF} {k : ℕ} {tv tu : QBFV Φ k} {lift : PortV → QBFV Φ k}
    {pk : PortCoreKind} {pid : PortId Φ} {req : BitReq Φ} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hbr : some req = pk.bitReq pid) (hmode : req.mode ≠ .both)
    (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortCoreGeom tv tu lift pk τ μ) :
    PortCoreGeom tv tu lift pk τ' μ' := by
  cases pk <;> simp only [PortCoreKind.bitReq, Option.some.injEq, reduceCtorEq] at hbr
  · rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4],
      sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩
  · subst hbr; exact (hmode rfl).elim
  · subst hbr; exact (hmode rfl).elim
  · subst hbr; exact (hmode rfl).elim
  · subst hbr; exact (hmode rfl).elim
  · rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by rw [h, h1], by rw [h, h2], by rw [h, h3], by rw [h, h4],
      sinkRest_congr (fun s => h (.tin s)) h5, sinkRest_congr (fun s => h (.tq s)) h6⟩

theorem portActive_congr_bit {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {caller : QBFV Φ k} {lift : PortV → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hmode : req.mode ≠ .both) (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortActive Φ k v kind slot caller lift div₁ a_in a (some req) τ μ) :
    PortActive Φ k v kind slot caller lift div₂ a_in a (some req) τ' μ' := by
  rcases hp with ⟨hent, h1 | ⟨hd, pk, hpg, hps, hbr, _⟩⟩
  · cases h1.2.1
  · exact ⟨by rw [h, hent], Or.inr ⟨by rw [h, hd], pk,
      portCoreGeom_congr_bit hbr hmode h hpg, hps, hbr, fun hc => by cases hc⟩⟩

theorem portUnwind_congr_bit {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hmode : req.mode ≠ .both) (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hp : PortUnwind Φ k v kind slot ret lift div₁ a_in a (some req) τ μ) :
    PortUnwind Φ k v kind slot ret lift div₂ a_in a (some req) τ' μ' := by
  rcases hp with ⟨hs, hout, h1 | h2 | ⟨hd, pk, hpg, hbr, _⟩⟩
  · cases h1.2.1
  · cases h2.2.1
  · exact ⟨hs, by rw [h, hout], Or.inr (Or.inr ⟨by rw [h, hd], pk,
      portCoreGeom_congr_bit hbr hmode h hpg, hbr, fun hc => by cases hc⟩)⟩

theorem modUnwind_congr_bit {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hmode : req.mode ≠ .both) (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hu : ModUnwind Φ k M ret lift div₁ a_in a (some req) τ μ) :
    ModUnwind Φ k M ret lift div₂ a_in a (some req) τ' μ' := by
  cases M with
  | noop => cases hu.2.1
  | fail => exact False.elim hu
  | port v kind slot => exact portUnwind_congr_bit hmode h hu
  | seq2 m0 m1 => cases hu.2.1
  | choice m0 m1 => cases hu.2.1
  | forallVar v s0 s1 body => cases hu.2.1

theorem forallDispStage_congr_bit {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV} {im io : Fin 4}
    {kmain kother : PortKind} {smain sother : ℕ}
    {div₁ div₂ : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {req : BitReq Φ} {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)} {bA bA' : Prop}
    (hko : (kmain = .r0 ∧ smain = s0 ∧ kother = .r1 ∧ sother = s1) ∨
      (kmain = .r1 ∧ smain = s1 ∧ kother = .r0 ∧ sother = s0))
    (hdiv : (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        portCount (.forallVar v s0 s1 body) dpid.v dpid.kind dpid.slot = 0)
    (hmode : req.mode ≠ .both) (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (hb : bA → bA')
    (hstage : ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo
      im io kmain kother smain sother div₁ a_stage a (some req) τ μ bA) :
    ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo
      im io kmain kother smain sother div₂ a_stage a (some req) τ' μ' bA' := by
  have hdivB : (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        portCount body dpid.v dpid.kind dpid.slot = 0 := by
    rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
    · exact Or.inl h1
    · simp only [portCount, Nat.add_eq_zero_iff] at h0
      exact Or.inr ⟨dpid, hd1, hd2, h0.2⟩
  have hdivP : ∀ (kd : PortKind) (sl : ℕ),
      ((kd = .r0 ∧ sl = s0) ∨ (kd = .r1 ∧ sl = s1) ∨ (kd = .f01 ∧ sl = 0) ∨ (kd = .f10 ∧ sl = 0)) →
      (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        dpid ≠ ⟨v, kd, sl⟩ := by
    intro kd sl hkd
    rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
    · exact Or.inl h1
    · simp only [portCount, Nat.add_eq_zero_iff] at h0
      refine Or.inr ⟨dpid, hd1, hd2, fun heq => ?_⟩
      subst heq
      rcases hkd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h0
  have hkm : (kmain = .r0 ∧ smain = s0) ∨ (kmain = .r1 ∧ smain = s1) ∨ (kmain = .f01 ∧ smain = 0) ∨ (kmain = .f10 ∧ smain = 0) := by
    rcases hko with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  have hko' : (kother = .r0 ∧ sother = s0) ∨ (kother = .r1 ∧ sother = s1) ∨ (kother = .f01 ∧ sother = 0) ∨ (kother = .f10 ∧ sother = 0) := by
    rcases hko with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
  rcases hstage with ⟨hav, hf01, hf10, ⟨hmc, hde, st⟩ | st⟩
  · refine ⟨hav,
      portQuietDiv_congr_bit (hdivP .f01 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (2, pv)))) hf01,
      portQuietDiv_congr_bit (hdivP .f10 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (3, pv)))) hf10,
      Or.inl ⟨by rw [h, hmc], by rw [h, hde], ?_⟩⟩
    rcases st with s | s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1], by rw [h, s.2.2.2.1],
        portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) s.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) s.2.2.2.2.2.1,
        hb s.2.2.2.2.2.2⟩)
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1], by rw [h, s.2.2.2.1],
        modUnwind_congr_bit body hmode (fun z => h (.inr (.inl z))) s.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) s.2.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) s.2.2.2.2.2.2⟩)))
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1], by rw [h, s.2.2.2.1],
        s.2.2.2.2.1,
        modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) s.2.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP kother sother hko') (fun pv => h (.inr (.inr (io, pv)))) s.2.2.2.2.2.2.1,
        portActive_congr_bit hmode (fun pv => h (.inr (.inr (im, pv)))) s.2.2.2.2.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1], by rw [h, s.2.2.2.1],
        s.2.2.2.2.1,
        modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) s.2.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP kmain smain hkm) (fun pv => h (.inr (.inr (im, pv)))) s.2.2.2.2.2.2.1,
        portActive_congr_bit hmode (fun pv => h (.inr (.inr (io, pv)))) s.2.2.2.2.2.2.2⟩))))))
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1], by rw [h, s.2.2.2.1],
        s.2.2.2.2.1,
        portUnwind_congr_bit hmode (fun pv => h (.inr (.inr (im, pv)))) s.2.2.2.2.2.1,
        modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) s.2.2.2.2.2.2.1,
        portQuietDiv_congr_bit (hdivP kother sother hko') (fun pv => h (.inr (.inr (io, pv)))) s.2.2.2.2.2.2.2⟩))))))))
    · cases s.2.1
  · cases st.2.1

theorem modActive_congr_bit {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div₁ div₂ : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ τ' : QBFV Φ k}
    {μ μ' : Matching (QBFV Φ k)}
    (hdiv : (div₁ = none ∧ div₂ = none) ∨
      ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
        portCount M dpid.v dpid.kind dpid.slot = 0)
    (hmode : req.mode ≠ .both) (h : ∀ u, μ'.val (lift u) = μ.val (lift u))
    (ha : ModActive Φ k M caller ret lift div₁ a_in a (some req) τ μ) :
    ModActive Φ k M caller ret lift div₂ a_in a (some req) τ' μ' := by
  induction M generalizing caller ret a_in with
  | noop => cases ha.2.1
  | fail => cases ha.2.1
  | port v kind slot => exact portActive_congr_bit hmode h ha
  | seq2 m0 m1 ih0 ih1 =>
    have hd0 : (div₁ = none ∧ div₂ = none) ∨ ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧ portCount m0 dpid.v dpid.kind dpid.slot = 0 := by
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0; exact Or.inr ⟨dpid, hd1, hd2, h0.1⟩
    have hd1 : (div₁ = none ∧ div₂ = none) ∨ ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧ portCount m1 dpid.v dpid.kind dpid.slot = 0 := by
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0; exact Or.inr ⟨dpid, hd1, hd2, h0.2⟩
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [h, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1],
        ih0 hd0 (fun z => h (.inr (.inl z))) s.2.2.2.1,
        modQuietDiv_congr_bit m1 hd1 (fun z => h (.inr (.inr z))) s.2.2.2.2⟩)
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1],
        modUnwind_congr_bit m0 hmode (fun z => h (.inr (.inl z))) s.2.2.2.1,
        modQuietDiv_congr_bit m1 hd1 (fun z => h (.inr (.inr z))) s.2.2.2.2⟩)))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, ha1⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1],
        modQuietDiv_congr_bit m0 hd0 (fun z => h (.inr (.inl z))) s.2.2.2.1,
        ⟨a1, hs0, ih1 hd1 (fun z => h (.inr (.inr z))) ha1⟩⟩)))))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, hu1⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1],
        modQuietDiv_congr_bit m0 hd0 (fun z => h (.inr (.inl z))) s.2.2.2.1,
        ⟨a1, hs0, modUnwind_congr_bit m1 hmode (fun z => h (.inr (.inr z))) hu1⟩⟩)))))))
    · cases s.2.1
  | choice m0 m1 ih0 ih1 =>
    have hd0 : (div₁ = none ∧ div₂ = none) ∨ ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧ portCount m0 dpid.v dpid.kind dpid.slot = 0 := by
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0; exact Or.inr ⟨dpid, hd1, hd2, h0.1⟩
    have hd1 : (div₁ = none ∧ div₂ = none) ∨ ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧ portCount m1 dpid.v dpid.kind dpid.slot = 0 := by
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0; exact Or.inr ⟨dpid, hd1, hd2, h0.2⟩
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [h, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1],
        ih0 hd0 (fun z => h (.inr (.inl z))) s.2.2.1,
        modQuietDiv_congr_bit m1 hd1 (fun z => h (.inr (.inr z))) s.2.2.2⟩)
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1],
        modUnwind_congr_bit m0 hmode (fun z => h (.inr (.inl z))) s.2.2.1,
        modQuietDiv_congr_bit m1 hd1 (fun z => h (.inr (.inr z))) s.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1],
        ih1 hd1 (fun z => h (.inr (.inr z))) s.2.2.1,
        modQuietDiv_congr_bit m0 hd0 (fun z => h (.inr (.inl z))) s.2.2.2⟩))))
    · cases s.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1],
        modUnwind_congr_bit m1 hmode (fun z => h (.inr (.inr z))) s.2.2.1,
        modQuietDiv_congr_bit m0 hd0 (fun z => h (.inr (.inl z))) s.2.2.2⟩))))))
    · cases s.2.1
  | forallVar v s0 s1 body ih =>
    have hdivB : (div₁ = none ∧ div₂ = none) ∨ ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧ portCount body dpid.v dpid.kind dpid.slot = 0 := by
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0; exact Or.inr ⟨dpid, hd1, hd2, h0.2⟩
    have hdivP : ∀ (kd : PortKind) (sl : ℕ),
        ((kd = .r0 ∧ sl = s0) ∨ (kd = .r1 ∧ sl = s1) ∨ (kd = .f01 ∧ sl = 0) ∨ (kd = .f10 ∧ sl = 0)) →
        (div₁ = none ∧ div₂ = none) ∨
        ∃ dpid, (div₁ = none ∨ div₁ = some dpid) ∧ (div₂ = none ∨ div₂ = some dpid) ∧
          dpid ≠ ⟨v, kd, sl⟩ := by
      intro kd sl hkd
      rcases hdiv with h1 | ⟨dpid, hd1, hd2, h0⟩
      · exact Or.inl h1
      · simp only [portCount, Nat.add_eq_zero_iff] at h0
        refine Or.inr ⟨dpid, hd1, hd2, fun heq => ?_⟩
        subst heq
        rcases hkd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h0
    rcases ha with ⟨hent, hain, st⟩
    refine ⟨by rw [h, hent], hain, ?_⟩
    rcases st with s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [h, s.1], by rw [h, s.2.1], by rw [h, s.2.2.1],
        forallDispStage_congr_bit (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hdiv hmode h (ih hdivB (fun z => h (.inr (.inl z)))) s.2.2.2⟩)
    · rcases s with ⟨hdr, hm0, hm2, hm3, a1, hs1, ha1v, st1⟩
      refine Or.inr (Or.inr (Or.inl ⟨⟨by rw [h, hdr.1], by rw [h, hdr.2.1], by rw [h, hdr.2.2.1], by rw [h, hdr.2.2.2]⟩,
        by rw [h, hm0], by rw [h, hm2], by rw [h, hm3], a1, hs1, ha1v, ?_⟩))
      rcases st1 with t | t | t | t | t
      · cases t.2.1
      · exact Or.inr (Or.inl ⟨by rw [h, t.1], by rw [h, t.2.1],
          modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) t.2.2.1,
          portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) t.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) t.2.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .f10 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (3, pv)))) t.2.2.2.2.2.1,
          portActive_congr_bit hmode (fun pv => h (.inr (.inr (2, pv)))) t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, t.1], by rw [h, t.2.1],
          modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) t.2.2.1,
          portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) t.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) t.2.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .f10 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (3, pv)))) t.2.2.2.2.2.1,
          portUnwind_congr_bit hmode (fun pv => h (.inr (.inr (2, pv)))) t.2.2.2.2.2.2⟩)))
      · cases t.2.1
    · rcases s with ⟨hm0, hm1, hm3, a1, hs1, ha1v, hst2⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, hm0], by rw [h, hm1], by rw [h, hm3], a1, hs1, ha1v,
        forallDispStage_congr_bit (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hdiv hmode h (ih hdivB (fun z => h (.inr (.inl z)))) hst2⟩)))
    · rcases s with ⟨hdr, hm0, hm1, hm2, a1, a3, hs1, ha1v, hs3, ha3v, st3⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [h, hdr.1], by rw [h, hdr.2.1], by rw [h, hdr.2.2.1], by rw [h, hdr.2.2.2]⟩,
        by rw [h, hm0], by rw [h, hm1], by rw [h, hm2], a1, a3, hs1, ha1v, hs3, ha3v, ?_⟩)))
      rcases st3 with t | t | t | t | t
      · cases t.2.1
      · exact Or.inr (Or.inl ⟨by rw [h, t.1], by rw [h, t.2.1],
          modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) t.2.2.1,
          portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) t.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) t.2.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .f01 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (2, pv)))) t.2.2.2.2.2.1,
          portActive_congr_bit hmode (fun pv => h (.inr (.inr (3, pv)))) t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h, t.1], by rw [h, t.2.1],
          modQuietDiv_congr_bit body hdivB (fun z => h (.inr (.inl z))) t.2.2.1,
          portQuietDiv_congr_bit (hdivP .r0 s0 (Or.inl ⟨rfl, rfl⟩)) (fun pv => h (.inr (.inr (0, pv)))) t.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .r1 s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun pv => h (.inr (.inr (1, pv)))) t.2.2.2.2.1,
          portQuietDiv_congr_bit (hdivP .f01 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun pv => h (.inr (.inr (2, pv)))) t.2.2.2.2.2.1,
          portUnwind_congr_bit hmode (fun pv => h (.inr (.inr (3, pv)))) t.2.2.2.2.2.2⟩)))
      · cases t.2.1
theorem modUnwind_br_pid {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hu : ModUnwind Φ k M ret lift div a_in a (some req) τ μ)
    {dpid : PortId Φ} (hne : dpid ≠ req.pid) :
    portCount M dpid.v dpid.kind dpid.slot = 0 := by
  cases M with
  | noop => cases hu.2.1
  | fail => exact False.elim hu
  | port v kind slot =>
    rcases hu with ⟨_, _, h1 | h2 | ⟨_, pk, _, hbr, _⟩⟩
    · cases h1.2.1
    · cases h2.2.1
    · have hpid : req.pid = ⟨v, kind, slot⟩ := by
        cases pk <;> simp [PortCoreKind.bitReq] at hbr
        all_goals subst hbr; rfl
      have hne' : ¬(v = dpid.v ∧ kind = dpid.kind ∧ slot = dpid.slot) := by
        rintro ⟨hv, hk, hs⟩; exact hne (by cases dpid; dsimp only at hv hk hs; subst hv hk hs; exact hpid.symm)
      simp [portCount, hne']
  | seq2 m0 m1 => cases hu.2.1
  | choice m0 m1 => cases hu.2.1
  | forallVar v s0 s1 body => cases hu.2.1

theorem portActive_br_pid {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {caller : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hp : PortActive Φ k v kind slot caller lift div a_in a (some req) τ μ) :
    req.pid = ⟨v, kind, slot⟩ := by
  rcases hp with ⟨_, h1 | ⟨_, pk, _, _, hbr, _⟩⟩
  · cases h1.2.1
  · cases pk <;> simp [PortCoreKind.bitReq] at hbr
    all_goals subst hbr; rfl

theorem portUnwind_br_pid {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hp : PortUnwind Φ k v kind slot ret lift div a_in a (some req) τ μ) :
    req.pid = ⟨v, kind, slot⟩ := by
  rcases hp with ⟨_, _, h1 | h2 | ⟨_, pk, _, hbr, _⟩⟩
  · cases h1.2.1
  · cases h2.2.1
  · cases pk <;> simp [PortCoreKind.bitReq] at hbr
    all_goals subst hbr; rfl

theorem forallPort_div_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {dpid : PortId Φ} {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hτ : μ.val τ = τ) (hne : τ ≠ w) (hneq : μ.val τ ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (i : Fin 4) (kd : PortKind) (sl : ℕ)
    (hi : (i = 0 ∧ kd = .r0 ∧ sl = s0) ∨ (i = 1 ∧ kd = .r1 ∧ sl = s1) ∨
      (i = 2 ∧ kd = .f01 ∧ sl = 0) ∨ (i = 3 ∧ kd = .f10 ∧ sl = 0))
    (heq : dpid = ⟨v, kd, sl⟩)
    (hp : PortQuietDiv Φ k v kd sl (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) (some dpid) τ μ) :
    ∃ τ', PortQuietDiv Φ k v kd sl (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) (some dpid) τ' (blockingMove μ hne hneq) ∧
      ∀ z, (∀ pv, z ≠ .inl (.mod (emb (.inr (.inr (i, pv)))))) → (blockingMove μ hne hneq).val z = μ.val z := by
  subst heq
  have hpd : PortDiv (fun pv => .inl (.mod (emb (.inr (.inr (i, pv)))))) (portTu Φ k v kd sl) τ μ := by
    simpa [PortQuietDiv] using hp
  have hinj : Function.Injective (fun pv => (.inl (.mod (emb (.inr (.inr (i, pv))))) : QBFV Φ k)) :=
    fun _ _ h => by injection h with h; injection h with h; cases E.hinj h; rfl
  rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨τ', h', hfr⟩ := portDiv_step hk hinj (fun u => (modEmb_forallPort0 E).hpref u) hpad hpd hτ hne hneq h1 h2
    exact ⟨τ', by simpa [PortQuietDiv] using h', hfr⟩
  · obtain ⟨τ', h', hfr⟩ := portDiv_step hk hinj (fun u => (modEmb_forallPort1 E).hpref u) hpad hpd hτ hne hneq h1 h2
    exact ⟨τ', by simpa [PortQuietDiv] using h', hfr⟩
  · obtain ⟨τ', h', hfr⟩ := portDiv_step hk hinj (fun u => (modEmb_forallPort2 E).hpref u) hpad hpd hτ hne hneq h1 h2
    exact ⟨τ', by simpa [PortQuietDiv] using h', hfr⟩
  · obtain ⟨τ', h', hfr⟩ := portDiv_step hk hinj (fun u => (modEmb_forallPort3 E).hpref u) hpad hpd hτ hne hneq h1 h2
    exact ⟨τ', by simpa [PortQuietDiv] using h', hfr⟩
theorem modEmb_disj_of_count_zero {Φ : QBF} {k : ℕ} {M : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    (h0 : portCount M dpid.v dpid.kind dpid.slot = 0) :
    ∀ u pv, emb u ≠ g pv := by
  rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, _⟩ | hd
  · exfalso; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
  · exact hd

theorem portQuietDiv_step_on_port {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {slot : ℕ} {caller ret : QBFV Φ k} {emb : PortV → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.port v kind slot) caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    {div₁ div₂ : Option (PortId Φ)}
    (hd1 : div₁ = none ∨ div₁ = some dpid) (hd2 : div₂ = none ∨ div₂ = some dpid)
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hg_step : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₁ τ μ →
      PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₂ τ' μ')
    (hp : PortQuietDiv Φ k v kind slot (fun pv => .inl (.mod (emb pv))) div₁ τ μ) :
    PortQuietDiv Φ k v kind slot (fun pv => .inl (.mod (emb pv))) div₂ τ' μ' := by
  by_cases heq : dpid = ⟨v, kind, slot⟩
  · subst heq
    have hge : g = emb := by
      have h1 := E.hport v kind slot id (by simp [findPort])
      rw [hg] at h1; exact Option.some.inj h1
    subst hge; exact hg_step hp
  · have h0 : portCount (.port v kind slot) dpid.v dpid.kind dpid.slot = 0 := by
      have hne : ¬(v = dpid.v ∧ kind = dpid.kind ∧ slot = dpid.slot) := by
        rintro ⟨hv, hk, hs⟩; exact heq (by cases dpid; dsimp only at hv hk hs; subst hv hk hs; rfl)
      simp [portCount, hne]
    have hdisj := modEmb_disj_of_count_zero E hg h0
    exact portQuietDiv_congr_bit (Or.inr ⟨dpid, hd1, hd2, heq⟩) (fun u => hfr (emb u) (hdisj u)) hp

theorem modQuietDiv_step_on_port {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    {div₁ div₂ : Option (PortId Φ)}
    (hd1 : div₁ = none ∨ div₁ = some dpid) (hd2 : div₂ = none ∨ div₂ = some dpid)
    {a : Fin Φ.qprefix.length → Bool} {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hg_step : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₁ τ μ →
      PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₂ τ' μ')
    (hq : ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) div₁ a τ μ) :
    ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) div₂ a τ' μ' := by
  by_cases h0 : portCount M dpid.v dpid.kind dpid.slot = 0
  · exact modQuietDiv_congr_bit M (Or.inr ⟨dpid, hd1, hd2, h0⟩)
      (fun u => hfr (emb u) (modEmb_disj_of_count_zero E hg h0 u)) hq
  · induction M generalizing caller ret with
    | noop => simp [portCount] at h0
    | fail => simp [portCount] at h0
    | port v kind slot => exact portQuietDiv_step_on_port E hg hd1 hd2 hfr hg_step hq
    | seq2 m0 m1 ih0 ih1 =>
      rcases hq with ⟨h1, h2, h3, hm0, hm1⟩
      have hdisjL : ∀ s : SeqV, ∀ pv, emb (.inl s) ≠ g pv := by
        intro s pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
        · simp only [findPort] at hf
          cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
          | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
          | none =>
            rw [hf0] at hf
            cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
            | none => rw [hf1] at hf; cases hf
            | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
        · exact hd (.inl s) pv h
      have hfrL : ∀ s : SeqV, μ'.val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
        fun s => hfr _ (hdisjL s)
      have hle := E.hcount dpid.v dpid.kind dpid.slot; simp only [portCount] at h0 hle
      by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m0, h2], by rw [hfrL .m1, h3],
          modQuietDiv_congr_bit m0 (Or.inr ⟨dpid, hd1, hd2, hc0⟩) (fun u => hfr _ (modEmb_disj_of_count_zero (modEmb_seq0 E) hg hc0 u)) hm0,
          ih1 (modEmb_seq1 E) hm1 hc1⟩
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m0, h2], by rw [hfrL .m1, h3],
          ih0 (modEmb_seq0 E) hm0 hc0,
          modQuietDiv_congr_bit m1 (Or.inr ⟨dpid, hd1, hd2, hc1⟩) (fun u => hfr _ (modEmb_disj_of_count_zero (modEmb_seq1 E) hg hc1 u)) hm1⟩
    | choice m0 m1 ih0 ih1 =>
      rcases hq with ⟨h1, h2, hm0, hm1⟩
      have hdisjL : ∀ c : ChoiceV, ∀ pv, emb (.inl c) ≠ g pv := by
        intro c pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
        · simp only [findPort] at hf
          cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
          | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
          | none =>
            rw [hf0] at hf
            cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
            | none => rw [hf1] at hf; cases hf
            | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
        · exact hd (.inl c) pv h
      have hfrL : ∀ c : ChoiceV, μ'.val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
        fun c => hfr _ (hdisjL c)
      have hle := E.hcount dpid.v dpid.kind dpid.slot; simp only [portCount] at h0 hle
      by_cases hc0 : portCount m0 dpid.v dpid.kind dpid.slot = 0
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot ≠ 0 := by omega
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m, h2],
          modQuietDiv_congr_bit m0 (Or.inr ⟨dpid, hd1, hd2, hc0⟩) (fun u => hfr _ (modEmb_disj_of_count_zero (modEmb_choice0 E) hg hc0 u)) hm0,
          ih1 (modEmb_choice1 E) hm1 hc1⟩
      · have hc1 : portCount m1 dpid.v dpid.kind dpid.slot = 0 := by omega
        exact ⟨by rw [hfrL .ent, h1], by rw [hfrL .m, h2],
          ih0 (modEmb_choice0 E) hm0 hc0,
          modQuietDiv_congr_bit m1 (Or.inr ⟨dpid, hd1, hd2, hc1⟩) (fun u => hfr _ (modEmb_disj_of_count_zero (modEmb_choice1 E) hg hc1 u)) hm1⟩
    | forallVar v s0 s1 body ih =>
      rcases hq with ⟨hav, h1, h2, h3, h4, h5, h6, h7, h8, h9, hbody, hp0, hp1, hp2, hp3⟩
      have hdisjL : ∀ f : ForallV, ∀ pv, emb (.inl f) ≠ g pv := by
        intro f pv h
        rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, rfl⟩ | hd
        · simp only [findPort] at hfp
          split_ifs at hfp
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · injection hfp with hfp; subst hfp; cases E.hinj h
          · cases hfb : findPort body dpid.v dpid.kind dpid.slot with
            | none => rw [hfb] at hfp; cases hfp
            | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
        · exact hd (.inl f) pv h
      have hfrL : ∀ f : ForallV, μ'.val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
        fun f => hfr _ (hdisjL f)
      have hbody' : ModQuietDiv Φ k body (fun z => .inl (.mod (emb (.inr (.inl z))))) div₂ a τ' μ' := by
        by_cases hcb : portCount body dpid.v dpid.kind dpid.slot = 0
        · exact modQuietDiv_congr_bit body (Or.inr ⟨dpid, hd1, hd2, hcb⟩) (fun u => hfr _ (modEmb_disj_of_count_zero (modEmb_forallBody E) hg hcb u)) hbody
        · exact ih (modEmb_forallBody E) hbody hcb
      exact ⟨hav, by rw [hfrL .ent, h1], by rw [hfrL (.m 0), h2], by rw [hfrL (.m 1), h3],
        by rw [hfrL (.m 2), h4], by rw [hfrL (.m 3), h5], by rw [hfrL .de, h6], by rw [hfrL .mbt, h7],
        by rw [hfrL .mb0, h8], by rw [hfrL .mb1, h9], hbody',
        portQuietDiv_step_on_port (modEmb_forallPort0 E) hg hd1 hd2 hfr hg_step hp0,
        portQuietDiv_step_on_port (modEmb_forallPort1 E) hg hd1 hd2 hfr hg_step hp1,
        portQuietDiv_step_on_port (modEmb_forallPort2 E) hg hd1 hd2 hfr hg_step hp2,
        portQuietDiv_step_on_port (modEmb_forallPort3 E) hg hd1 hd2 hfr hg_step hp3⟩
theorem forallDispStage_step_on_port {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV} {im io : Fin 4}
    {kmain kother : PortKind} {smain sother : ℕ}
    (hko : (im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ smain = s0 ∧ kother = .r1 ∧ sother = s1) ∨
      (im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ smain = s1 ∧ kother = .r0 ∧ sother = s0))
    {div₁ div₂ : Option (PortId Φ)}
    (hd1 : div₁ = none ∨ div₁ = some dpid) (hd2 : div₂ = none ∨ div₂ = some dpid)
    {a_stage a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    (hne : dpid ≠ req.pid) (hmode : req.mode ≠ .both)
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)} {bA bA' : Prop}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hg_step : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₁ τ μ →
      PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₂ τ' μ')
    (hb : bA → bA')
    (hstage : ForallDispStage Φ k v s0 s1 body (fun z => .inl (.mod (emb z))) val pc mc pr mbm om mbo oo
      im io kmain kother smain sother div₁ a_stage a (some req) τ μ bA) :
    ForallDispStage Φ k v s0 s1 body (fun z => .inl (.mod (emb z))) val pc mc pr mbm om mbo oo
      im io kmain kother smain sother div₂ a_stage a (some req) τ' μ' bA' := by
  have hdisjL : ∀ f : ForallV, ∀ pv, emb (.inl f) ≠ g pv := by
    intro f pv h
    rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, rfl⟩ | hd
    · simp only [findPort] at hfp
      split_ifs at hfp
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · cases hfb : findPort body dpid.v dpid.kind dpid.slot with
        | none => rw [hfb] at hfp; cases hfp
        | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
    · exact hd (.inl f) pv h
  have hfrL : ∀ f : ForallV, μ'.val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
    fun f => hfr _ (hdisjL f)
  have hE0 := modEmb_forallPort0 E
  have hE1 := modEmb_forallPort1 E
  have hE2 := modEmb_forallPort2 E
  have hE3 := modEmb_forallPort3 E
  have hEB := modEmb_forallBody E
  have hP0 := portQuietDiv_step_on_port hE0 hg hd1 hd2 hfr hg_step
  have hP1 := portQuietDiv_step_on_port hE1 hg hd1 hd2 hfr hg_step
  have hP2 := portQuietDiv_step_on_port hE2 hg hd1 hd2 hfr hg_step
  have hP3 := portQuietDiv_step_on_port hE3 hg hd1 hd2 hfr hg_step
  have hMB := modQuietDiv_step_on_port body hEB hg hd1 hd2 (a := a) hfr hg_step
  have hfr_port : ∀ (i : Fin 4) (kd : PortKind) (sl : ℕ)
      (hpi : (i = 0 ∧ kd = .r0 ∧ sl = s0) ∨ (i = 1 ∧ kd = .r1 ∧ sl = s1))
      (hpid : req.pid = ⟨v, kd, sl⟩),
      ∀ pv, μ'.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) = μ.val (.inl (.mod (emb (.inr (.inr (i, pv)))))) := by
    intro i kd sl hpi hpid pv
    have h0 : portCount (.port v kd sl) dpid.v dpid.kind dpid.slot = 0 := by
      have hne' : ¬(v = dpid.v ∧ kd = dpid.kind ∧ sl = dpid.slot) := by
        rintro ⟨hv, hk', hs'⟩; exact hne (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; exact hpid.symm)
      simp [portCount, hne']
    rcases hpi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hfr _ (modEmb_disj_of_count_zero hE0 hg h0 pv)
    · exact hfr _ (modEmb_disj_of_count_zero hE1 hg h0 pv)
  rcases hstage with ⟨hav, hf01, hf10, ⟨hmc, hde, st⟩ | st⟩
  · refine ⟨hav, hP2 hf01, hP3 hf10, Or.inl ⟨by rw [hfrL, hmc], by rw [hfrL, hde], ?_⟩⟩
    rcases st with s | s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
        hP0 s.2.2.2.2.1, hP1 s.2.2.2.2.2.1, hb s.2.2.2.2.2.2⟩)
    · cases s.2.1
    · have hcb : portCount body dpid.v dpid.kind dpid.slot = 0 := modUnwind_br_pid body s.2.2.2.2.1 hne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
        modUnwind_congr_bit body hmode (fun z => hfr _ (modEmb_disj_of_count_zero hEB hg hcb z)) s.2.2.2.2.1,
        hP0 s.2.2.2.2.2.1, hP1 s.2.2.2.2.2.2⟩)))
    · cases s.2.1
    · rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hMB s.2.2.2.2.2.1, hP1 s.2.2.2.2.2.2.1,
          portActive_congr_bit hmode (hfr_port 0 .r0 smain (Or.inl ⟨rfl, rfl, rfl⟩) (portActive_br_pid s.2.2.2.2.2.2.2)) s.2.2.2.2.2.2.2⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hMB s.2.2.2.2.2.1, hP0 s.2.2.2.2.2.2.1,
          portActive_congr_bit hmode (hfr_port 1 .r1 smain (Or.inr ⟨rfl, rfl, rfl⟩) (portActive_br_pid s.2.2.2.2.2.2.2)) s.2.2.2.2.2.2.2⟩)))))
    · rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hMB s.2.2.2.2.2.1, hP0 s.2.2.2.2.2.2.1,
          portActive_congr_bit hmode (hfr_port 1 .r1 sother (Or.inr ⟨rfl, rfl, rfl⟩) (portActive_br_pid s.2.2.2.2.2.2.2)) s.2.2.2.2.2.2.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hMB s.2.2.2.2.2.1, hP1 s.2.2.2.2.2.2.1,
          portActive_congr_bit hmode (hfr_port 0 .r0 sother (Or.inl ⟨rfl, rfl, rfl⟩) (portActive_br_pid s.2.2.2.2.2.2.2)) s.2.2.2.2.2.2.2⟩))))))
    · cases s.2.1
    · rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1,
          portUnwind_congr_bit hmode (hfr_port 0 .r0 smain (Or.inl ⟨rfl, rfl, rfl⟩) (portUnwind_br_pid s.2.2.2.2.2.1)) s.2.2.2.2.2.1,
          hMB s.2.2.2.2.2.2.1, hP1 s.2.2.2.2.2.2.2⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1,
          portUnwind_congr_bit hmode (hfr_port 1 .r1 smain (Or.inr ⟨rfl, rfl, rfl⟩) (portUnwind_br_pid s.2.2.2.2.2.1)) s.2.2.2.2.2.1,
          hMB s.2.2.2.2.2.2.1, hP0 s.2.2.2.2.2.2.2⟩))))))))
    · cases s.2.1
  · cases st.2.1

theorem modActive_step_on_port {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    {div₁ div₂ : Option (PortId Φ)}
    (hd1 : div₁ = none ∨ div₁ = some dpid) (hd2 : div₂ = none ∨ div₂ = some dpid)
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    (hne : dpid ≠ req.pid) (hmode : req.mode ≠ .both)
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hg_step : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₁ τ μ →
      PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) div₂ τ' μ')
    (ha : ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) div₁ a_in a (some req) τ μ) :
    ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) div₂ a_in a (some req) τ' μ' := by
  induction M generalizing caller ret a_in with
  | noop => cases ha.2.1
  | fail => cases ha.2.1
  | port v kind slot =>
    have hpid := portActive_br_pid ha
    have h0 : portCount (.port v kind slot) dpid.v dpid.kind dpid.slot = 0 := by
      have hne' : ¬(v = dpid.v ∧ kind = dpid.kind ∧ slot = dpid.slot) := by
        rintro ⟨hv, hk', hs'⟩; exact hne (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; exact hpid.symm)
      simp [portCount, hne']
    exact portActive_congr_bit hmode (fun u => hfr _ (modEmb_disj_of_count_zero E hg h0 u)) ha
  | seq2 m0 m1 ih0 ih1 =>
    have hdisjL : ∀ s : SeqV, ∀ pv, emb (.inl s) ≠ g pv := by
      intro s pv h
      rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
      · simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
        | none =>
          rw [hf0] at hf
          cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
          | none => rw [hf1] at hf; cases hf
          | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
      · exact hd (.inl s) pv h
    have hfrL : ∀ s : SeqV, μ'.val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
      fun s => hfr _ (hdisjL s)
    have hE0 := modEmb_seq0 E; have hE1 := modEmb_seq1 E
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [hfrL, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        ih0 hE0 s.2.2.2.1, modQuietDiv_step_on_port m1 hE1 hg hd1 hd2 hfr hg_step s.2.2.2.2⟩)
    · cases s.2.1
    · have h0 := modUnwind_br_pid m0 s.2.2.2.1 hne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        modUnwind_congr_bit m0 hmode (fun z => hfr _ (modEmb_disj_of_count_zero hE0 hg h0 z)) s.2.2.2.1,
        modQuietDiv_step_on_port m1 hE1 hg hd1 hd2 hfr hg_step s.2.2.2.2⟩)))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, ha1⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        modQuietDiv_step_on_port m0 hE0 hg hd1 hd2 hfr hg_step s.2.2.2.1,
        ⟨a1, hs0, ih1 hE1 ha1⟩⟩)))))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, hu1⟩
      have h0 := modUnwind_br_pid m1 hu1 hne
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        modQuietDiv_step_on_port m0 hE0 hg hd1 hd2 hfr hg_step s.2.2.2.1,
        ⟨a1, hs0, modUnwind_congr_bit m1 hmode (fun z => hfr _ (modEmb_disj_of_count_zero hE1 hg h0 z)) hu1⟩⟩)))))))
    · cases s.2.1
  | choice m0 m1 ih0 ih1 =>
    have hdisjL : ∀ c : ChoiceV, ∀ pv, emb (.inl c) ≠ g pv := by
      intro c pv h
      rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨f, hf, rfl⟩ | hd
      · simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => rw [hf0] at hf; injection hf with hf; subst hf; cases E.hinj h
        | none =>
          rw [hf0] at hf
          cases hf1 : findPort m1 dpid.v dpid.kind dpid.slot with
          | none => rw [hf1] at hf; cases hf
          | some f1 => rw [hf1] at hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf; cases E.hinj h
      · exact hd (.inl c) pv h
    have hfrL : ∀ c : ChoiceV, μ'.val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
      fun c => hfr _ (hdisjL c)
    have hE0 := modEmb_choice0 E; have hE1 := modEmb_choice1 E
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [hfrL, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        ih0 hE0 s.2.2.1, modQuietDiv_step_on_port m1 hE1 hg hd1 hd2 hfr hg_step s.2.2.2⟩)
    · cases s.2.1
    · have h0 := modUnwind_br_pid m0 s.2.2.1 hne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        modUnwind_congr_bit m0 hmode (fun z => hfr _ (modEmb_disj_of_count_zero hE0 hg h0 z)) s.2.2.1,
        modQuietDiv_step_on_port m1 hE1 hg hd1 hd2 hfr hg_step s.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        ih1 hE1 s.2.2.1, modQuietDiv_step_on_port m0 hE0 hg hd1 hd2 hfr hg_step s.2.2.2⟩))))
    · cases s.2.1
    · have h0 := modUnwind_br_pid m1 s.2.2.1 hne
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        modUnwind_congr_bit m1 hmode (fun z => hfr _ (modEmb_disj_of_count_zero hE1 hg h0 z)) s.2.2.1,
        modQuietDiv_step_on_port m0 hE0 hg hd1 hd2 hfr hg_step s.2.2.2⟩))))))
    · cases s.2.1
  | forallVar v s0 s1 body ih =>
    have hdisjL : ∀ f : ForallV, ∀ pv, emb (.inl f) ≠ g pv := by
      intro f pv h
      rcases E.hsub dpid.v dpid.kind dpid.slot g hg with ⟨fp, hfp, rfl⟩ | hd
      · simp only [findPort] at hfp
        split_ifs at hfp
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · cases hfb : findPort body dpid.v dpid.kind dpid.slot with
          | none => rw [hfb] at hfp; cases hfp
          | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
      · exact hd (.inl f) pv h
    have hfrL : ∀ f : ForallV, μ'.val (.inl (.mod (emb (.inl f)))) = μ.val (.inl (.mod (emb (.inl f)))) :=
      fun f => hfr _ (hdisjL f)
    have hEB := modEmb_forallBody E
    have hE0 := modEmb_forallPort0 E; have hE1 := modEmb_forallPort1 E
    have hE2 := modEmb_forallPort2 E; have hE3 := modEmb_forallPort3 E
    have hP0 := portQuietDiv_step_on_port hE0 hg hd1 hd2 hfr hg_step
    have hP1 := portQuietDiv_step_on_port hE1 hg hd1 hd2 hfr hg_step
    have hP2 := portQuietDiv_step_on_port hE2 hg hd1 hd2 hfr hg_step
    have hP3 := portQuietDiv_step_on_port hE3 hg hd1 hd2 hfr hg_step
    have hMB := modQuietDiv_step_on_port body hEB hg hd1 hd2 (a := a) hfr hg_step
    rcases ha with ⟨hent, hain, st⟩
    refine ⟨by rw [hfrL, hent], hain, ?_⟩
    rcases st with s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        forallDispStage_step_on_port E hg (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hd1 hd2 hne hmode hfr hg_step (ih hEB) s.2.2.2⟩)
    · rcases s with ⟨hdr, hm0, hm2, hm3, a1, hs1, ha1v, st1⟩
      refine Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL, hdr.1], by rw [hfrL, hdr.2.1], by rw [hfrL, hdr.2.2.1], by rw [hfrL, hdr.2.2.2]⟩,
        by rw [hfrL, hm0], by rw [hfrL, hm2], by rw [hfrL, hm3], a1, hs1, ha1v, ?_⟩))
      have h02 : ∀ (hpid : req.pid = ⟨v, .f01, 0⟩), portCount (.port v .f01 0) dpid.v dpid.kind dpid.slot = 0 := by
        intro hpid
        have hne' : ¬(v = dpid.v ∧ PortKind.f01 = dpid.kind ∧ 0 = dpid.slot) := by
          rintro ⟨hv, hk', hs'⟩; exact hne (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; exact hpid.symm)
        simp [portCount, hne']
      rcases st1 with t | t | t | t | t
      · cases t.2.1
      · exact Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          hMB t.2.2.1, hP0 t.2.2.2.1, hP1 t.2.2.2.2.1, hP3 t.2.2.2.2.2.1,
          portActive_congr_bit hmode (fun pv => hfr _ (modEmb_disj_of_count_zero hE2 hg (h02 (portActive_br_pid t.2.2.2.2.2.2)) pv)) t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          hMB t.2.2.1, hP0 t.2.2.2.1, hP1 t.2.2.2.2.1, hP3 t.2.2.2.2.2.1,
          portUnwind_congr_bit hmode (fun pv => hfr _ (modEmb_disj_of_count_zero hE2 hg (h02 (portUnwind_br_pid t.2.2.2.2.2.2)) pv)) t.2.2.2.2.2.2⟩)))
      · cases t.2.1
    · rcases s with ⟨hm0, hm1, hm3, a1, hs1, ha1v, hst2⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, hm0], by rw [hfrL, hm1], by rw [hfrL, hm3], a1, hs1, ha1v,
        forallDispStage_step_on_port E hg (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hd1 hd2 hne hmode hfr hg_step (ih hEB) hst2⟩)))
    · rcases s with ⟨hdr, hm0, hm1, hm2, a1, a3, hs1, ha1v, hs3, ha3v, st3⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL, hdr.1], by rw [hfrL, hdr.2.1], by rw [hfrL, hdr.2.2.1], by rw [hfrL, hdr.2.2.2]⟩,
        by rw [hfrL, hm0], by rw [hfrL, hm1], by rw [hfrL, hm2], a1, a3, hs1, ha1v, hs3, ha3v, ?_⟩)))
      have h03 : ∀ (hpid : req.pid = ⟨v, .f10, 0⟩), portCount (.port v .f10 0) dpid.v dpid.kind dpid.slot = 0 := by
        intro hpid
        have hne' : ¬(v = dpid.v ∧ PortKind.f10 = dpid.kind ∧ 0 = dpid.slot) := by
          rintro ⟨hv, hk', hs'⟩; exact hne (by cases dpid; dsimp only at hv hk' hs'; subst hv hk' hs'; exact hpid.symm)
        simp [portCount, hne']
      rcases st3 with t | t | t | t | t
      · cases t.2.1
      · exact Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          hMB t.2.2.1, hP0 t.2.2.2.1, hP1 t.2.2.2.2.1, hP2 t.2.2.2.2.2.1,
          portActive_congr_bit hmode (fun pv => hfr _ (modEmb_disj_of_count_zero hE3 hg (h03 (portActive_br_pid t.2.2.2.2.2.2)) pv)) t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          hMB t.2.2.1, hP0 t.2.2.2.1, hP1 t.2.2.2.2.1, hP2 t.2.2.2.2.2.1,
          portUnwind_congr_bit hmode (fun pv => hfr _ (modEmb_disj_of_count_zero hE3 hg (h03 (portUnwind_br_pid t.2.2.2.2.2.2)) pv)) t.2.2.2.2.2.2⟩)))
      · cases t.2.1
theorem bitInv_change_τ_of_div {Φ : QBF} {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {dpid : PortId Φ} {τ τ' : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hb : BitInv Φ k a br (some dpid) τ μ) : BitInv Φ k a br (some dpid) τ' μ := by
  refine ⟨hb.1, fun v => ?_⟩
  have hv := hb.2 v
  cases br with
  | none => exact hv
  | some req =>
    dsimp only at hv ⊢
    split_ifs at hv ⊢ with hveq
    · rcases hv with ⟨ai, bi, hbi, hsp, hord, hmode⟩
      refine ⟨ai, bi, hbi, hsp, hord, ?_⟩
      cases hm : req.mode with
      | both => rw [hm] at hmode; cases hmode.1
      | inOnly =>
        rw [hm] at hmode; rcases hmode with ⟨hf, h1 | h2⟩
        · cases h1.1
        · exact ⟨hf, Or.inr h2⟩
      | cOnly =>
        rw [hm] at hmode; rcases hmode with ⟨hf, h1 | h2⟩
        · cases h1.1
        · exact ⟨hf, Or.inr h2⟩
    · exact hv

theorem invAt_div_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {dpid : PortId Φ} {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinv : InvAt Φ k a br (some dpid) τ μ) (hτ : μ.val τ = τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ) :
    Inv Φ k (blockingMove μ hne hneq) := by
  rcases hinv with ⟨hpad, hroot, hbit⟩
  cases br with
  | none => cases hbit.1 rfl
  | some req =>
    have hbv := hbit.2 req.pid.v
    simp only [ite_true] at hbv
    rcases hbv with ⟨ai, bi, hbi, _, _, hmode_data⟩
    have hdata : req.mode ≠ .both ∧ dpid ≠ req.pid ∧
        ∃ g, findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g := by
      cases hm : req.mode with
      | both => rw [hm] at hmode_data; cases hmode_data.1
      | inOnly =>
        rw [hm] at hmode_data
        rcases hmode_data.2 with h0 | ⟨dp, hdp, _, hdne, _, g, hg, _⟩
        · cases h0.1
        · cases hdp; exact ⟨(by intro h; cases h), hdne, g, hg⟩
      | cOnly =>
        rw [hm] at hmode_data
        rcases hmode_data.2 with h0 | ⟨dp, hdp, _, hdne, _, g, hg, _⟩
        · cases h0.1
        · cases hdp; exact ⟨(by intro h; cases h), hdne, g, hg⟩
    rcases hdata with ⟨hmode_ne, hdpid_ne, g, hg⟩
    rcases hroot with r1 | r2 | r3 | r4 | r5 | r6
    · cases r1.1
    · cases r2.1
    · cases r3.1
    · cases r4.1
    · rcases r5 with ⟨hsrc, hmr, hfin, a0, hact⟩
      have hpg : PortDiv (fun pv => .inl (.mod (g pv))) (portTu Φ k dpid.v dpid.kind dpid.slot) τ μ := by
        rcases findPort_modActive_of_br_some (compileProg Φ) hact hg with ⟨hpid, _⟩ | hq
        · exact (hdpid_ne (by cases dpid; exact hpid.symm)).elim
        · simpa [PortQuietDiv] using hq
      obtain ⟨c, r, hpref⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hinj : Function.Injective (fun pv => (.inl (.mod (g pv)) : QBFV Φ k)) :=
        fun _ _ h => findPort_injective (compileProg Φ) dpid.v dpid.kind dpid.slot hg (by injection h with h; injection h)
      obtain ⟨τ', hpg', hfr_all⟩ := portDiv_step hk hinj hpref hpad hpg hτ hne hneq h1 h2
      have hact' : ModActive Φ k (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
          (fun w => .inl (.mod w)) (some dpid) a0 a (some req) τ' (blockingMove μ hne hneq) :=
        modActive_step_on_port (compileProg Φ) (modEmb_compileProg Φ k) hg (Or.inr rfl) (Or.inr rfl)
          hdpid_ne hmode_ne (fun u hu => hfr_all (.inl (.mod u)) fun pv h => hu pv (by injection h with h; injection h))
          (fun _ => by simpa [PortQuietDiv] using hpg') hact
      have hroot' : RootInv Φ k a (some req) (some dpid) τ' (blockingMove μ hne hneq) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
          by rw [hfr_all (.inl (.root .src)) (fun _ h => by cases h), hsrc],
          by rw [hfr_all (.inl (.root .mr)) (fun _ h => by cases h), hmr],
          by rw [hfr_all (.inl (.root .fin)) (fun _ h => by cases h), hfin],
          a0, hact'⟩))))
      have hbit' : BitInv Φ k a (some req) (some dpid) τ' (blockingMove μ hne hneq) :=
        bitInv_change_τ_of_div (bitInv_congr (fun v i hi => hfr_all (bitV Φ k v i hi) (fun _ h => by unfold bitV at h; cases h)) hbit)
      exact ⟨a, some req, some dpid, τ', padsPaired_blockingMove hk hpad hτ hne hneq h2, hroot', hbit'⟩
    · rcases r6 with ⟨_, _, _, a0, hu⟩
      have h0 := modUnwind_br_pid (compileProg Φ) hu hdpid_ne
      rw [← findPort_eq_none_iff] at h0; rw [h0] at hg; cases hg
theorem not_inForallVars_of_count_zero {n : ℕ} (M : Prog n) (v : Fin n)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10)
    (h0 : portCount M v kind 0 = 0) : ¬ InForallVars M v := by
  induction M with
  | noop => simp [InForallVars]
  | fail => simp [InForallVars]
  | port _ _ _ => simp [InForallVars]
  | seq2 m0 m1 ih0 ih1 =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    rintro (h | h)
    · exact ih0 h0.1 h
    · exact ih1 h0.2 h
  | choice m0 m1 ih0 ih1 =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    rintro (h | h)
    · exact ih0 h0.1 h
    · exact ih1 h0.2 h
  | forallVar v' s0 s1 body ih =>
    simp only [portCount, Nat.add_eq_zero_iff] at h0
    rintro (rfl | h)
    · rcases hk with rfl | rfl <;> simp at h0
    · exact ih h0.2 h

theorem modQuietDiv_update_a {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {lift : ModV M → QBFV Φ k} {a a' : Fin Φ.qprefix.length → Bool}
    {v : Fin Φ.qprefix.length} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (ha' : ∀ w, w ≠ v → a' w = a w)
    (hnf : ¬ InForallVars M v)
    (hq : ModQuietDiv Φ k M lift none a τ μ) :
    ModQuietDiv Φ k M lift none a' τ μ := by
  induction M with
  | noop => exact hq
  | fail => exact hq
  | port _ _ _ => exact hq
  | seq2 m0 m1 ih0 ih1 =>
    exact ⟨hq.1, hq.2.1, hq.2.2.1, ih0 (fun h => hnf (Or.inl h)) hq.2.2.2.1,
      ih1 (fun h => hnf (Or.inr h)) hq.2.2.2.2⟩
  | choice m0 m1 ih0 ih1 =>
    exact ⟨hq.1, hq.2.1, ih0 (fun h => hnf (Or.inl h)) hq.2.2.1,
      ih1 (fun h => hnf (Or.inr h)) hq.2.2.2⟩
  | forallVar v' s0 s1 body ih =>
    have hne : v' ≠ v := fun h => hnf (Or.inl h)
    rcases hq with ⟨hav, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb, hp0, hp1, hp2, hp3⟩
    exact ⟨by rw [ha' v' hne, hav], h1, h2, h3, h4, h5, h6, h7, h8, h9,
      ih (fun h => hnf (Or.inr h)) hb, hp0, hp1, hp2, hp3⟩

theorem modQuietDiv_step_on_req {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {req : BitReq Φ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f)
    {a a' : Fin Φ.qprefix.length → Bool}
    (ha' : a' = a ∨ (req.pid.kind = .f01 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v true) ∨
      (req.pid.kind = .f10 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v false))
    (h0 : portCount M req.pid.v req.pid.kind req.pid.slot = 0)
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hq : ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) none a τ μ) :
    ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) none a' τ' μ' := by
  have hdisj := modEmb_disj_of_count_zero E hf h0
  have h1 := modQuietDiv_congr M (fun u => hfr (emb u) (hdisj u)) (modQuietDiv_change_τ M hq (τ' := τ'))
  rcases ha' with rfl | ⟨hk1, hs1, rfl⟩ | ⟨hk2, hs2, rfl⟩
  · exact h1
  · have h0' : portCount M req.pid.v .f01 0 = 0 := by simpa [hk1, hs1] using h0
    exact modQuietDiv_update_a M (fun w hw => by simp [Function.update, hw])
      (not_inForallVars_of_count_zero M req.pid.v .f01 (Or.inl rfl) h0') h1
  · have h0' : portCount M req.pid.v .f10 0 = 0 := by simpa [hk2, hs2] using h0
    exact modQuietDiv_update_a M (fun w hw => by simp [Function.update, hw])
      (not_inForallVars_of_count_zero M req.pid.v .f10 (Or.inr rfl) h0') h1

theorem portCount_pos_of_modUnwind_br {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hu : ModUnwind Φ k M ret lift div a_in a (some req) τ μ) :
    portCount M req.pid.v req.pid.kind req.pid.slot ≠ 0 := by
  cases M with
  | port v kind slot => rw [portUnwind_br_pid hu]; simp [portCount]
  | noop => cases hu.2.1
  | fail => exact False.elim hu
  | seq2 _ _ => cases hu.2.1
  | choice _ _ => cases hu.2.1
  | forallVar _ _ _ _ => cases hu.2.1

theorem portCount_pos_of_modActive_br {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (ha : ModActive Φ k M caller ret lift div a_in a (some req) τ μ) :
    portCount M req.pid.v req.pid.kind req.pid.slot ≠ 0 := by
  induction M generalizing caller ret a_in with
  | noop => cases ha.2.1
  | fail => cases ha.2.1
  | port v kind slot =>
    rw [portActive_br_pid ha]; simp [portCount]
  | seq2 m0 m1 ih0 ih1 =>
    simp only [portCount]
    rcases ha.2 with s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · have := ih0 s.2.2.2.1; omega
    · cases s.2.1
    · have := portCount_pos_of_modUnwind_br m0 s.2.2.2.1; omega
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨_, _, ha1⟩; have := ih1 ha1; omega
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨_, _, hu1⟩; have := portCount_pos_of_modUnwind_br m1 hu1; omega
    · cases s.2.1
  | choice m0 m1 ih0 ih1 =>
    simp only [portCount]
    rcases ha.2 with s | s | s | s | s | s | s | s
    · cases s.2.1
    · have := ih0 s.2.2.1; omega
    · cases s.2.1
    · have := portCount_pos_of_modUnwind_br m0 s.2.2.1; omega
    · have := ih1 s.2.2.1; omega
    · cases s.2.1
    · have := portCount_pos_of_modUnwind_br m1 s.2.2.1; omega
    · cases s.2.1
  | forallVar v s0 s1 body ih =>
    simp only [portCount]
    have hdisp : ∀ {val pc mc pr mbm om mbo oo im io kmain kother smain sother a_st}
        (hko : (kmain = .r0 ∧ smain = s0 ∧ kother = .r1 ∧ sother = s1) ∨
          (kmain = .r1 ∧ smain = s1 ∧ kother = .r0 ∧ sother = s0)),
        ForallDispStage Φ k v s0 s1 body (fun z => lift z) val pc mc pr mbm om mbo oo
          im io kmain kother smain sother div a_st a (some req) τ μ
          (ModActive Φ k body (lift (.inl .di)) (lift (.inl .be)) (fun z => lift (.inr (.inl z))) div a_st a (some req) τ μ) →
        (if v = req.pid.v ∧ req.pid.kind = .r0 ∧ req.pid.slot = s0 then 1 else 0) +
        (if v = req.pid.v ∧ req.pid.kind = .r1 ∧ req.pid.slot = s1 then 1 else 0) +
        (if v = req.pid.v ∧ req.pid.kind = .f01 ∧ req.pid.slot = 0 then 1 else 0) +
        (if v = req.pid.v ∧ req.pid.kind = .f10 ∧ req.pid.slot = 0 then 1 else 0) +
        portCount body req.pid.v req.pid.kind req.pid.slot ≠ 0 := by
      intro val pc mc pr mbm om mbo oo im io kmain kother smain sother a_st hko hst
      rcases hst.2.2.2 with ⟨_, _, s⟩ | s
      · rcases s with s | s | s | s | s | s | s | s | s | s
        · cases s.2.1
        · have := ih s.2.2.2.2.2.2; omega
        · cases s.2.1
        · have := portCount_pos_of_modUnwind_br body s.2.2.2.2.1; omega
        · cases s.2.1
        · have hpid := portActive_br_pid s.2.2.2.2.2.2.2
          rcases hko with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> (rw [hpid]; simp)
        · have hpid := portActive_br_pid s.2.2.2.2.2.2.2
          rcases hko with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> (rw [hpid]; simp)
        · cases s.2.1
        · have hpid := portUnwind_br_pid s.2.2.2.2.2.1
          rcases hko with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> (rw [hpid]; simp)
        · cases s.2.1
      · cases s.2.1
    rcases ha.2.2 with s | s | s | s | s
    · cases s.2.1
    · exact hdisp (Or.inl ⟨rfl, rfl, rfl, rfl⟩) s.2.2.2
    · rcases s with ⟨_, _, _, _, _, _, _, t | t | t | t | t⟩
      · cases t.2.1
      · rw [portActive_br_pid t.2.2.2.2.2.2]; simp
      · cases t.2.1
      · rw [portUnwind_br_pid t.2.2.2.2.2.2]; simp
      · cases t.2.1
    · rcases s with ⟨_, _, _, _, _, _, hst⟩
      exact hdisp (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hst
    · rcases s with ⟨_, _, _, _, _, _, _, _, _, _, t | t | t | t | t⟩
      · cases t.2.1
      · rw [portActive_br_pid t.2.2.2.2.2.2]; simp
      · cases t.2.1
      · rw [portUnwind_br_pid t.2.2.2.2.2.2]; simp
      · cases t.2.1

theorem modUnwind_step_on_req {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {req : BitReq Φ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f)
    {a_in a a' : Fin Φ.qprefix.length → Bool} {br' : Option (BitReq Φ)}
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hpu_step : ∀ ret' a_in',
      PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (f pv))) none a_in' a (some req) τ μ →
      a' = a ∧ PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (f pv))) none a_in' a br' τ' μ')
    (hu : ModUnwind Φ k M ret (fun z => .inl (.mod (emb z))) none a_in a (some req) τ μ) :
    a' = a ∧ ModUnwind Φ k M ret (fun z => .inl (.mod (emb z))) none a_in a' br' τ' μ' := by
  rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf hpu_step
  cases M with
  | noop => cases hu.2.1
  | fail => exact False.elim hu
  | seq2 _ _ => cases hu.2.1
  | choice _ _ => cases hu.2.1
  | forallVar _ _ _ _ => cases hu.2.1
  | port v kind slot =>
    dsimp only [ModUnwind] at hu ⊢
    have hpid := portUnwind_br_pid hu; dsimp only at hpid; cases hpid
    have hfe : f = emb := by
      have h1 := E.hport rv rk rs id (by simp [findPort])
      rw [hf] at h1; exact Option.some.inj h1
    subst hfe
    obtain ⟨haa, hu'⟩ := hpu_step ret a_in hu
    exact ⟨haa, haa ▸ hu'⟩

theorem forallDispStage_step_on_req {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {req : BitReq Φ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV} {im io : Fin 4}
    {kmain kother : PortKind} {smain sother : ℕ}
    (hko : (im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ smain = s0 ∧ kother = .r1 ∧ sother = s1) ∨
      (im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ smain = s1 ∧ kother = .r0 ∧ sother = s0))
    {a_stage a a' : Fin Φ.qprefix.length → Bool} {br' : Option (BitReq Φ)}
    (ha' : a' = a ∨ (req.pid.kind = .f01 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v true) ∨
      (req.pid.kind = .f10 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v false))
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)} {bA bA' : Prop}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hpa_step : ∀ c' a_in',
      PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a (some req) τ μ →
      PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a' br' τ' μ')
    (hpu_step : ∀ r' a_in',
      PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot r' (fun pv => .inl (.mod (f pv))) none a_in' a (some req) τ μ →
      a' = a ∧ PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot r' (fun pv => .inl (.mod (f pv))) none a_in' a br' τ' μ')
    (hb : bA → portCount body req.pid.v req.pid.kind req.pid.slot ≠ 0 → bA')
    (hb_pos : bA → portCount body req.pid.v req.pid.kind req.pid.slot ≠ 0)
    (hstage : ForallDispStage Φ k v s0 s1 body (fun z => .inl (.mod (emb z))) val pc mc pr mbm om mbo oo
      im io kmain kother smain sother none a_stage a (some req) τ μ bA) :
    ForallDispStage Φ k v s0 s1 body (fun z => .inl (.mod (emb z))) val pc mc pr mbm om mbo oo
      im io kmain kother smain sother none a_stage a' br' τ' μ' bA' := by
  rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step hb hb_pos
  have hdisjL : ∀ fv : ForallV, ∀ pv, emb (.inl fv) ≠ f pv := by
    intro fv pv h
    rcases E.hsub rv rk rs f hf with ⟨fp, hfp, rfl⟩ | hd
    · simp only [findPort] at hfp
      split_ifs at hfp
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · injection hfp with hfp; subst hfp; cases E.hinj h
      · cases hfb : findPort body rv rk rs with
        | none => rw [hfb] at hfp; cases hfp
        | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
    · exact hd (.inl fv) pv h
  have hfrL : ∀ fv : ForallV, μ'.val (.inl (.mod (emb (.inl fv)))) = μ.val (.inl (.mod (emb (.inl fv)))) :=
    fun fv => hfr _ (hdisjL fv)
  have hE0 := modEmb_forallPort0 E; have hE1 := modEmb_forallPort1 E
  have hE2 := modEmb_forallPort2 E; have hE3 := modEmb_forallPort3 E
  have hEB := modEmb_forallBody E
  have hle := E.hcount rv rk rs; simp only [portCount] at hle
  have hnot_flip : (⟨rv, rk, rs⟩ : PortId Φ) ≠ ⟨v, .f01, 0⟩ ∧ (⟨rv, rk, rs⟩ : PortId Φ) ≠ ⟨v, .f10, 0⟩ := by
    have hnot : ∀ kd, (kd = .f01 ∨ kd = .f10) → (⟨rv, rk, rs⟩ : PortId Φ) ≠ ⟨v, kd, 0⟩ := by
      intro kd hkd heq; cases heq
      have hcb0 : portCount body v rk 0 = 0 := by
        have hc := E.hcount v rk 0; simp only [portCount] at hc
        rcases hkd with rfl | rfl <;> (simp at hc; omega)
      rcases hstage.2.2.2 with ⟨_, _, st⟩ | st
      · rcases st with s | s | s | s | s | s | s | s | s | s
        · cases s.2.1
        · exact hb_pos s.2.2.2.2.2.2 hcb0
        · cases s.2.1
        · exact portCount_pos_of_modUnwind_br body s.2.2.2.2.1 hcb0
        · cases s.2.1
        · have hpid := portActive_br_pid s.2.2.2.2.2.2.2
          rcases hko with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, _, _, _⟩ <;> rcases hkd with rfl | rfl <;> cases hpid
        · have hpid := portActive_br_pid s.2.2.2.2.2.2.2
          rcases hko with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> rcases hkd with rfl | rfl <;> cases hpid
        · cases s.2.1
        · have hpid := portUnwind_br_pid s.2.2.2.2.2.1
          rcases hko with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, _, _, _⟩ <;> rcases hkd with rfl | rfl <;> cases hpid
        · cases s.2.1
      · cases st.2.1
    exact ⟨hnot .f01 (Or.inl rfl), hnot .f10 (Or.inr rfl)⟩
  have ha'v : a' v = a v := by
    rcases ha' with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · have hne : v ≠ rv := by rintro rfl; exact hnot_flip.1 rfl
      simp [Function.update, hne]
    · have hne : v ≠ rv := by rintro rfl; exact hnot_flip.2 rfl
      simp [Function.update, hne]
  have hP2_0 : portCount (.port v .f01 0) rv rk rs = 0 := by
    have : ¬(v = rv ∧ PortKind.f01 = rk ∧ 0 = rs) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hnot_flip.1 rfl
    simp [portCount, this]
  have hP3_0 : portCount (.port v .f10 0) rv rk rs = 0 := by
    have : ¬(v = rv ∧ PortKind.f10 = rk ∧ 0 = rs) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hnot_flip.2 rfl
    simp [portCount, this]
  rcases hstage with ⟨hav, hf01, hf10, ⟨hmc, hde, st⟩ | st⟩
  · refine ⟨by rw [ha'v, hav],
      portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE2 (dpid := ⟨rv, rk, rs⟩) hf hP2_0 pv)) (portQuietDiv_change_τ hf01),
      portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE3 (dpid := ⟨rv, rk, rs⟩) hf hP3_0 pv)) (portQuietDiv_change_τ hf10),
      Or.inl ⟨by rw [hfrL, hmc], by rw [hfrL, hde], ?_⟩⟩
    rcases st with s | s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · have hpos := hb_pos s.2.2.2.2.2.2
      have h00 : portCount (.port v .r0 s0) rv rk rs = 0 := by
        simp only [portCount]; split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; simp at hle; omega
        · rfl
      have h01 : portCount (.port v .r1 s1) rv rk rs = 0 := by
        simp only [portCount]; split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; simp at hle; omega
        · rfl
      exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
        portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨rv, rk, rs⟩) hf h00 pv)) (portQuietDiv_change_τ s.2.2.2.2.1),
        portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨rv, rk, rs⟩) hf h01 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.1),
        hb s.2.2.2.2.2.2 hpos⟩)
    · cases s.2.1
    · have hpos : 1 ≤ portCount body rv rk rs := Nat.pos_of_ne_zero (portCount_pos_of_modUnwind_br body s.2.2.2.2.1)
      have h00 : portCount (.port v .r0 s0) rv rk rs = 0 := by
        simp only [portCount]; split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; simp at hle; omega
        · rfl
      have h01 : portCount (.port v .r1 s1) rv rk rs = 0 := by
        simp only [portCount]; split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; simp at hle; omega
        · rfl
      obtain ⟨_, hu'⟩ := modUnwind_step_on_req body hEB hf hpu_step s.2.2.2.2.1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
        hu',
        portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨rv, rk, rs⟩) hf h00 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.1),
        portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨rv, rk, rs⟩) hf h01 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2)⟩)))
    · cases s.2.1
    · have hpid := portActive_br_pid s.2.2.2.2.2.2.2; dsimp only at hpid; cases hpid
      have haa : a' = a := by
        rcases ha' with rfl | ⟨hk1, _, _⟩ | ⟨hk2, _, _⟩
        · rfl
        · rcases hko with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, _, _, _⟩ <;> cases hk1
        · rcases hko with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, _, _, _⟩ <;> cases hk2
      subst haa
      rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hcb : portCount body v .r0 smain = 0 := by simp at hle; omega
        have h01 : portCount (.port v .r1 sother) v .r0 smain = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (0, pv))) := by
          have h1 := hE0.hport v .r0 smain id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r0, smain⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .r0, smain⟩) hf h01 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.1),
          hpa_step _ a' s.2.2.2.2.2.2.2⟩)))))
      · have hcb : portCount body v .r1 smain = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 sother) v .r1 smain = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (1, pv))) := by
          have h1 := hE1.hport v .r1 smain id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r1, smain⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .r1, smain⟩) hf h00 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.1),
          hpa_step _ a' s.2.2.2.2.2.2.2⟩)))))
    · have hpid := portActive_br_pid s.2.2.2.2.2.2.2; dsimp only at hpid; cases hpid
      have haa : a' = a := by
        rcases ha' with rfl | ⟨hk1, _, _⟩ | ⟨hk2, _, _⟩
        · rfl
        · rcases hko with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> cases hk1
        · rcases hko with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> cases hk2
      subst haa
      rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hcb : portCount body v .r1 sother = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 smain) v .r1 sother = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (1, pv))) := by
          have h1 := hE1.hport v .r1 sother id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r1, sother⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .r1, sother⟩) hf h00 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.1),
          hpa_step _ a' s.2.2.2.2.2.2.2⟩))))))
      · have hcb : portCount body v .r0 sother = 0 := by simp at hle; omega
        have h01 : portCount (.port v .r1 smain) v .r0 sother = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (0, pv))) := by
          have h1 := hE0.hport v .r0 sother id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r0, sother⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .r0, sother⟩) hf h01 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.1),
          hpa_step _ a' s.2.2.2.2.2.2.2⟩))))))
    · cases s.2.1
    · have hpid := portUnwind_br_pid s.2.2.2.2.2.1; dsimp only at hpid; cases hpid
      rcases hko with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hcb : portCount body v .r0 smain = 0 := by simp at hle; omega
        have h01 : portCount (.port v .r1 sother) v .r0 smain = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (0, pv))) := by
          have h1 := hE0.hport v .r0 smain id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        obtain ⟨haa, hpu'⟩ := hpu_step _ a s.2.2.2.2.2.1; subst haa
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hpu', modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r0, smain⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .r0, smain⟩) hf h01 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.2)⟩))))))))
      · have hcb : portCount body v .r1 smain = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 sother) v .r1 smain = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (1, pv))) := by
          have h1 := hE1.hport v .r1 smain id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        obtain ⟨haa, hpu'⟩ := hpu_step _ a s.2.2.2.2.2.1; subst haa
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1], by rw [hfrL, s.2.2.2.1],
          s.2.2.2.2.1, hpu', modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .r1, smain⟩, rmode⟩) hf (Or.inl rfl) hcb hfr s.2.2.2.2.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .r1, smain⟩) hf h00 pv)) (portQuietDiv_change_τ s.2.2.2.2.2.2.2)⟩))))))))
    · cases s.2.1
  · cases st.2.1
theorem modActive_step_on_req {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {req : BitReq Φ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f)
    {a_in a a' : Fin Φ.qprefix.length → Bool} {br' : Option (BitReq Φ)}
    (ha' : a' = a ∨ (req.pid.kind = .f01 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v true) ∨
      (req.pid.kind = .f10 ∧ req.pid.slot = 0 ∧ a' = Function.update a req.pid.v false))
    {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (hfr : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u)))
    (hpa_step : ∀ c' a_in',
      PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a (some req) τ μ →
      PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a' br' τ' μ')
    (hpu_step : ∀ r' a_in',
      PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot r' (fun pv => .inl (.mod (f pv))) none a_in' a (some req) τ μ →
      a' = a ∧ PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot r' (fun pv => .inl (.mod (f pv))) none a_in' a br' τ' μ')
    (ha : ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) none a_in a (some req) τ μ) :
    ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) none a_in a' br' τ' μ' := by
  induction M generalizing caller ret a_in with
  | noop => cases ha.2.1
  | fail => cases ha.2.1
  | port v kind slot =>
    rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step
    dsimp only [ModActive] at ha ⊢
    have hpid := portActive_br_pid ha; dsimp only at hpid; cases hpid
    have hfe : f = emb := by
      have h1 := E.hport v kind slot id (by simp [findPort])
      rw [hf] at h1; exact Option.some.inj h1
    subst hfe; exact hpa_step caller a_in ha
  | seq2 m0 m1 ih0 ih1 =>
    have hdisjL : ∀ s : SeqV, ∀ pv, emb (.inl s) ≠ f pv := by
      intro s pv h
      rcases E.hsub req.pid.v req.pid.kind req.pid.slot f hf with ⟨fp, hfp, rfl⟩ | hd
      · simp only [findPort] at hfp
        cases hf0 : findPort m0 req.pid.v req.pid.kind req.pid.slot with
        | some f0 => rw [hf0] at hfp; injection hfp with hfp; subst hfp; cases E.hinj h
        | none =>
          rw [hf0] at hfp
          cases hf1 : findPort m1 req.pid.v req.pid.kind req.pid.slot with
          | none => rw [hf1] at hfp; cases hfp
          | some f1 => rw [hf1] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
      · exact hd (.inl s) pv h
    have hfrL : ∀ s : SeqV, μ'.val (.inl (.mod (emb (.inl s)))) = μ.val (.inl (.mod (emb (.inl s)))) :=
      fun s => hfr _ (hdisjL s)
    have hE0 := modEmb_seq0 E; have hE1 := modEmb_seq1 E
    have hle := E.hcount req.pid.v req.pid.kind req.pid.slot; simp only [portCount] at hle
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [hfrL, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s | s
    · cases s.2.1
    · have h0 := portCount_pos_of_modActive_br m0 s.2.2.2.1
      have h1 : portCount m1 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        ih0 hE0 s.2.2.2.1, modQuietDiv_step_on_req m1 hE1 hf ha' h1 hfr s.2.2.2.2⟩)
    · cases s.2.1
    · have h0 := portCount_pos_of_modUnwind_br m0 s.2.2.2.1
      have h1 : portCount m1 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      obtain ⟨_, hu'⟩ := modUnwind_step_on_req m0 hE0 hf hpu_step s.2.2.2.1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        hu', modQuietDiv_step_on_req m1 hE1 hf ha' h1 hfr s.2.2.2.2⟩)))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, ha1⟩
      have h1 := portCount_pos_of_modActive_br m1 ha1
      have h0 : portCount m0 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        modQuietDiv_step_on_req m0 hE0 hf ha' h0 hfr s.2.2.2.1, ⟨a1, hs0, ih1 hE1 ha1⟩⟩)))))
    · cases s.2.1
    · rcases s.2.2.2.2 with ⟨a1, hs0, hu1⟩
      have h1 := portCount_pos_of_modUnwind_br m1 hu1
      have h0 : portCount m0 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      obtain ⟨_, hu'⟩ := modUnwind_step_on_req m1 hE1 hf hpu_step hu1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        modQuietDiv_step_on_req m0 hE0 hf ha' h0 hfr s.2.2.2.1, ⟨a1, hs0, hu'⟩⟩)))))))
    · cases s.2.1
  | choice m0 m1 ih0 ih1 =>
    have hdisjL : ∀ c : ChoiceV, ∀ pv, emb (.inl c) ≠ f pv := by
      intro c pv h
      rcases E.hsub req.pid.v req.pid.kind req.pid.slot f hf with ⟨fp, hfp, rfl⟩ | hd
      · simp only [findPort] at hfp
        cases hf0 : findPort m0 req.pid.v req.pid.kind req.pid.slot with
        | some f0 => rw [hf0] at hfp; injection hfp with hfp; subst hfp; cases E.hinj h
        | none =>
          rw [hf0] at hfp
          cases hf1 : findPort m1 req.pid.v req.pid.kind req.pid.slot with
          | none => rw [hf1] at hfp; cases hfp
          | some f1 => rw [hf1] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
      · exact hd (.inl c) pv h
    have hfrL : ∀ c : ChoiceV, μ'.val (.inl (.mod (emb (.inl c)))) = μ.val (.inl (.mod (emb (.inl c)))) :=
      fun c => hfr _ (hdisjL c)
    have hE0 := modEmb_choice0 E; have hE1 := modEmb_choice1 E
    have hle := E.hcount req.pid.v req.pid.kind req.pid.slot; simp only [portCount] at hle
    rcases ha with ⟨hent, st⟩
    refine ⟨by rw [hfrL, hent], ?_⟩
    rcases st with s | s | s | s | s | s | s | s
    · cases s.2.1
    · have h0 := portCount_pos_of_modActive_br m0 s.2.2.1
      have h1 : portCount m1 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        ih0 hE0 s.2.2.1, modQuietDiv_step_on_req m1 hE1 hf ha' h1 hfr s.2.2.2⟩)
    · cases s.2.1
    · have h0 := portCount_pos_of_modUnwind_br m0 s.2.2.1
      have h1 : portCount m1 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      obtain ⟨_, hu'⟩ := modUnwind_step_on_req m0 hE0 hf hpu_step s.2.2.1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        hu', modQuietDiv_step_on_req m1 hE1 hf ha' h1 hfr s.2.2.2⟩)))
    · have h1 := portCount_pos_of_modActive_br m1 s.2.2.1
      have h0 : portCount m0 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        ih1 hE1 s.2.2.1, modQuietDiv_step_on_req m0 hE0 hf ha' h0 hfr s.2.2.2⟩))))
    · cases s.2.1
    · have h1 := portCount_pos_of_modUnwind_br m1 s.2.2.1
      have h0 : portCount m0 req.pid.v req.pid.kind req.pid.slot = 0 := by omega
      obtain ⟨_, hu'⟩ := modUnwind_step_on_req m1 hE1 hf hpu_step s.2.2.1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1],
        hu', modQuietDiv_step_on_req m0 hE0 hf ha' h0 hfr s.2.2.2⟩))))))
    · cases s.2.1
  | forallVar v s0 s1 body ih =>
    have hdisjL : ∀ fv : ForallV, ∀ pv, emb (.inl fv) ≠ f pv := by
      intro fv pv h
      rcases E.hsub req.pid.v req.pid.kind req.pid.slot f hf with ⟨fp, hfp, rfl⟩ | hd
      · simp only [findPort] at hfp
        split_ifs at hfp
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · injection hfp with hfp; subst hfp; cases E.hinj h
        · cases hfb : findPort body req.pid.v req.pid.kind req.pid.slot with
          | none => rw [hfb] at hfp; cases hfp
          | some fb => rw [hfb] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp; cases E.hinj h
      · exact hd (.inl fv) pv h
    have hfrL : ∀ fv : ForallV, μ'.val (.inl (.mod (emb (.inl fv)))) = μ.val (.inl (.mod (emb (.inl fv)))) :=
      fun fv => hfr _ (hdisjL fv)
    have hEB := modEmb_forallBody E
    have hE0 := modEmb_forallPort0 E; have hE1 := modEmb_forallPort1 E
    have hE2 := modEmb_forallPort2 E; have hE3 := modEmb_forallPort3 E
    have hle := E.hcount req.pid.v req.pid.kind req.pid.slot; simp only [portCount] at hle
    rcases ha with ⟨hent, hain, st⟩
    refine ⟨by rw [hfrL, hent], hain, ?_⟩
    rcases st with s | s | s | s | s
    · cases s.2.1
    · exact Or.inr (Or.inl ⟨by rw [hfrL, s.1], by rw [hfrL, s.2.1], by rw [hfrL, s.2.2.1],
        forallDispStage_step_on_req E hf (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ha' hfr hpa_step hpu_step
          (fun hb _ => ih hEB hb) (fun hb => portCount_pos_of_modActive_br body hb) s.2.2.2⟩)
    · rcases s with ⟨hdr, hm0, hm2, hm3, a1, hs1, ha1v, st1⟩
      refine Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL, hdr.1], by rw [hfrL, hdr.2.1], by rw [hfrL, hdr.2.2.1], by rw [hfrL, hdr.2.2.2]⟩,
        by rw [hfrL, hm0], by rw [hfrL, hm2], by rw [hfrL, hm3], a1, hs1, ha1v, ?_⟩))
      rcases st1 with t | t | t | t | t
      · cases t.2.1
      · rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step hle
        have hpid := portActive_br_pid t.2.2.2.2.2.2; dsimp only at hpid; cases hpid
        have hcb : portCount body v .f01 0 = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 s0) v .f01 0 = 0 := by simp [portCount]
        have h01 : portCount (.port v .r1 s1) v .f01 0 = 0 := by simp [portCount]
        have h03 : portCount (.port v .f10 0) v .f01 0 = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (2, pv))) := by
          have h1 := hE2.hport v .f01 0 id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .f01, 0⟩, rmode⟩) hf ha' hcb hfr t.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .f01, 0⟩) hf h00 pv)) (portQuietDiv_change_τ t.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .f01, 0⟩) hf h01 pv)) (portQuietDiv_change_τ t.2.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE3 (dpid := ⟨v, .f01, 0⟩) hf h03 pv)) (portQuietDiv_change_τ t.2.2.2.2.2.1),
          hpa_step _ a1 t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step hle
        have hpid := portUnwind_br_pid t.2.2.2.2.2.2; dsimp only at hpid; cases hpid
        have hcb : portCount body v .f01 0 = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 s0) v .f01 0 = 0 := by simp [portCount]
        have h01 : portCount (.port v .r1 s1) v .f01 0 = 0 := by simp [portCount]
        have h03 : portCount (.port v .f10 0) v .f01 0 = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (2, pv))) := by
          have h1 := hE2.hport v .f01 0 id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        obtain ⟨haa, hpu'⟩ := hpu_step _ a1 t.2.2.2.2.2.2; subst haa
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .f01, 0⟩, rmode⟩) hf (Or.inl rfl) hcb hfr t.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .f01, 0⟩) hf h00 pv)) (portQuietDiv_change_τ t.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .f01, 0⟩) hf h01 pv)) (portQuietDiv_change_τ t.2.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE3 (dpid := ⟨v, .f01, 0⟩) hf h03 pv)) (portQuietDiv_change_τ t.2.2.2.2.2.1),
          hpu'⟩)))
      · cases t.2.1
    · rcases s with ⟨hm0, hm1, hm3, a1, hs1, ha1v, hst2⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, hm0], by rw [hfrL, hm1], by rw [hfrL, hm3], a1, hs1, ha1v,
        forallDispStage_step_on_req E hf (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ha' hfr hpa_step hpu_step
          (fun hb _ => ih hEB hb) (fun hb => portCount_pos_of_modActive_br body hb) hst2⟩)))
    · rcases s with ⟨hdr, hm0, hm1, hm2, a1, a3, hs1, ha1v, hs3, ha3v, st3⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL, hdr.1], by rw [hfrL, hdr.2.1], by rw [hfrL, hdr.2.2.1], by rw [hfrL, hdr.2.2.2]⟩,
        by rw [hfrL, hm0], by rw [hfrL, hm1], by rw [hfrL, hm2], a1, a3, hs1, ha1v, hs3, ha3v, ?_⟩)))
      rcases st3 with t | t | t | t | t
      · cases t.2.1
      · rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step hle
        have hpid := portActive_br_pid t.2.2.2.2.2.2; dsimp only at hpid; cases hpid
        have hcb : portCount body v .f10 0 = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 s0) v .f10 0 = 0 := by simp [portCount]
        have h01 : portCount (.port v .r1 s1) v .f10 0 = 0 := by simp [portCount]
        have h02 : portCount (.port v .f01 0) v .f10 0 = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (3, pv))) := by
          have h1 := hE3.hport v .f10 0 id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        exact Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .f10, 0⟩, rmode⟩) hf ha' hcb hfr t.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .f10, 0⟩) hf h00 pv)) (portQuietDiv_change_τ t.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .f10, 0⟩) hf h01 pv)) (portQuietDiv_change_τ t.2.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE2 (dpid := ⟨v, .f10, 0⟩) hf h02 pv)) (portQuietDiv_change_τ t.2.2.2.2.2.1),
          hpa_step _ a3 t.2.2.2.2.2.2⟩)
      · cases t.2.1
      · rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩; dsimp only at hf ha' hpa_step hpu_step hle
        have hpid := portUnwind_br_pid t.2.2.2.2.2.2; dsimp only at hpid; cases hpid
        have hcb : portCount body v .f10 0 = 0 := by simp at hle; omega
        have h00 : portCount (.port v .r0 s0) v .f10 0 = 0 := by simp [portCount]
        have h01 : portCount (.port v .r1 s1) v .f10 0 = 0 := by simp [portCount]
        have h02 : portCount (.port v .f01 0) v .f10 0 = 0 := by simp [portCount]
        have hfe : f = fun pv => emb (.inr (.inr (3, pv))) := by
          have h1 := hE3.hport v .f10 0 id (by simp [findPort]); rw [hf] at h1; exact Option.some.inj h1
        subst hfe
        obtain ⟨haa, hpu'⟩ := hpu_step _ a3 t.2.2.2.2.2.2; subst haa
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL, t.1], by rw [hfrL, t.2.1],
          modQuietDiv_step_on_req body hEB (req := ⟨⟨v, .f10, 0⟩, rmode⟩) hf (Or.inl rfl) hcb hfr t.2.2.1,
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE0 (dpid := ⟨v, .f10, 0⟩) hf h00 pv)) (portQuietDiv_change_τ t.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE1 (dpid := ⟨v, .f10, 0⟩) hf h01 pv)) (portQuietDiv_change_τ t.2.2.2.2.1),
          portQuietDiv_congr (fun pv => hfr _ (modEmb_disj_of_count_zero hE2 (dpid := ⟨v, .f10, 0⟩) hf h02 pv)) (portQuietDiv_change_τ t.2.2.2.2.2.1),
          hpu'⟩)))
      · cases t.2.1
theorem bitSplit_cascade_down {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a_i b_i : ℕ} {hb : b_i < bitLen Φ v} {μ : Matching (QBFV Φ k)}
    (hsp : BitSplit Φ k v a_i b_i μ)
    (hτ : μ.val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb)
    (hb2 : 2 ≤ b_i) (hpa : b_i - 1 ≠ a_i)
    (hne : bitV Φ k v b_i hb ≠ bitV Φ k v (b_i - 1) (by omega))
    (hneq : μ.val (bitV Φ k v b_i hb) ≠ bitV Φ k v (b_i - 1) (by omega)) :
    μ.val (bitV Φ k v (b_i - 1) (by omega)) = bitV Φ k v (b_i - 2) (by omega) ∧
    BitSplit Φ k v a_i (b_i - 2) (blockingMove μ hne hneq) ∧
    (blockingMove μ hne hneq).val (bitV Φ k v (b_i - 2) (by omega)) = bitV Φ k v (b_i - 2) (by omega) ∧
    (∀ z, z ≠ bitV Φ k v b_i hb → z ≠ bitV Φ k v (b_i - 1) (by omega) →
      z ≠ bitV Φ k v (b_i - 2) (by omega) → (blockingMove μ hne hneq).val z = μ.val z) := by
  have hL6 : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  rcases hsp with ⟨ha_lt, hb_lt, hpar, hmates⟩
  have hcas := bitSplitMate_step_cascade hLeven hL6 ha_lt hb2 hb_lt hpar hpa
  have hbi1_ne : b_i - 1 ≠ b_i := by omega
  have hμp : μ.val (bitV Φ k v (b_i - 1) (by omega)) = bitV Φ k v (b_i - 2) (by omega) := by
    have h1 := hmates ⟨b_i - 1, by omega⟩ hpa hbi1_ne
    simpa [bitV, hcas.1] using h1
  have hfr : ∀ z, z ≠ bitV Φ k v b_i hb → z ≠ bitV Φ k v (b_i - 1) (by omega) →
      z ≠ bitV Φ k v (b_i - 2) (by omega) → (blockingMove μ hne hneq).val z = μ.val z :=
    fun z h1 h2 h3 => blockingMove_apply_other' μ hτ hne hneq h1 h2 (by rw [hμp]; exact h3)
  refine ⟨hμp, ⟨ha_lt, by omega, by omega, fun idx hia hib2 => ?_⟩, ?_, hfr⟩
  · by_cases hidx_b : idx.val = b_i
    · have hEq : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) = bitV Φ k v b_i hb := by
        unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext hidx_b
      rw [hEq, blockingMove_apply_left μ hne hneq]
      unfold bitV; congr 1; congr 1; congr 1
      apply Fin.ext; dsimp only; rw [hidx_b, hcas.2.2.2.1]
    · by_cases hidx_p : idx.val = b_i - 1
      · have hEq : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) = bitV Φ k v (b_i - 1) (by omega) := by
          unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext hidx_p
        rw [hEq, blockingMove_apply_right μ hne hneq]
        unfold bitV; congr 1; congr 1; congr 1
        apply Fin.ext; dsimp only; rw [hidx_p, hcas.2.2.1]
      · have hne1 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v b_i hb :=
          fun h => hidx_b (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
        have hne2 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v (b_i - 1) (by omega) :=
          fun h => hidx_p (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
        have hne3 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v (b_i - 2) (by omega) :=
          fun h => hib2 (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
        rw [hfr _ hne1 hne2 hne3, hmates idx hia hidx_b]
        congr 1; congr 1; congr 1; exact Fin.ext (hcas.2.2.2.2 idx.val idx.isLt hia hidx_b hidx_p hib2).symm
  · rw [← hμp]
    have hne_old : μ.val (bitV Φ k v (b_i - 1) (by omega)) ≠ bitV Φ k v (b_i - 1) (by omega) := by
      rw [hμp]; intro h; unfold bitV at h; injection h with h; injection h with h
      have := congrArg (fun s => s.2.val) h; dsimp only at this; omega
    exact blockingMove_apply_old μ hτ hne hneq hne_old

theorem bitSplit_close_to_closed {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a_i b_i : ℕ} {ha : a_i < bitLen Φ v} {hb : b_i < bitLen Φ v}
    {val : Bool} {μ : Matching (QBFV Φ k)}
    (hsp : BitSplit Φ k v a_i b_i μ)
    (hτ : μ.val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb)
    (hpair : (val = false ∧ ((a_i + 1 = b_i ∧ a_i % 2 = 1) ∨ (a_i = 0 ∧ b_i = bitLen Φ v - 1))) ∨
      (val = true ∧ ((a_i + 1 = b_i ∧ a_i % 2 = 0) ∨ (a_i = 1 ∧ b_i = 0))))
    (hne : bitV Φ k v b_i hb ≠ bitV Φ k v a_i ha)
    (hneq : μ.val (bitV Φ k v b_i hb) ≠ bitV Φ k v a_i ha) :
    BitClosed Φ k v val (blockingMove μ hne hneq) := by
  have hL6 : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  rcases hsp with ⟨ha_lt, hb_lt, hpar, hmates⟩
  intro idx
  by_cases h1 : idx.val = b_i
  · have hEq : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) = bitV Φ k v b_i hb := by
      unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext h1
    rw [hEq, blockingMove_apply_left μ hne hneq]
    unfold bitV; congr 1; congr 1; congr 1; apply Fin.ext
    rcases hpair with ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩
    · simp only [Bool.false_eq_true, ite_false, bitMatch0]; split_ifs <;> dsimp only <;> omega
    · simp only [Bool.false_eq_true, ite_false, bitMatch0]; (split_ifs <;> dsimp only); omega
    · simp only [ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
    · simp only [ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
  · by_cases h2 : idx.val = a_i
    · have hEq : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) = bitV Φ k v a_i ha := by
        unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext h2
      rw [hEq, blockingMove_apply_right μ hne hneq]
      unfold bitV; congr 1; congr 1; congr 1; apply Fin.ext
      rcases hpair with ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩
      · simp only [Bool.false_eq_true, ite_false, bitMatch0]; split_ifs <;> dsimp only <;> omega
      · simp only [Bool.false_eq_true, ite_false, bitMatch0]; split_ifs; dsimp only
      · simp only [ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
      · simp only [ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
    · have hne1 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v b_i hb :=
        fun h => h1 (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
      have hne2 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v a_i ha :=
        fun h => h2 (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
      have hne3 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ μ.val (bitV Φ k v a_i ha) := by
        intro heq
        have hsym := match_symm heq.symm
        rw [hmates idx h2 h1] at hsym
        have hmate_eq : bitSplitMate (bitLen Φ v) a_i b_i idx.val = a_i := by
          unfold bitV at hsym; injection hsym with hsym; injection hsym with hsym; exact congrArg (fun s => s.2.val) hsym
        exact (bitSplitMate_ne_endpoints hLeven (by omega) ha_lt hb_lt hpar idx.isLt h2 h1).1 hmate_eq
      rw [blockingMove_apply_other' μ hτ hne hneq hne1 hne2 hne3, hmates idx h2 h1]
      congr 1; congr 1; congr 1; apply Fin.ext
      have hlt := idx.isLt
      have hdi_lt : (idx.val + bitLen Φ v - a_i) % bitLen Φ v < bitLen Φ v :=
        (cycDist_props hLeven ha_lt hlt).1
      have hdi_pos : 0 < (idx.val + bitLen Φ v - a_i) % bitLen Φ v := by
        have := (cycDist_props hLeven ha_lt hlt).2.1.not.mpr h2; omega
      have hdi_par : (idx.val + bitLen Φ v - a_i) % bitLen Φ v % 2 = 1 ↔ a_i % 2 ≠ idx.val % 2 :=
        (cycDist_props hLeven ha_lt hlt).2.2
      have hdi_ne_db : (idx.val + bitLen Φ v - a_i) % bitLen Φ v ≠ (b_i + bitLen Φ v - a_i) % bitLen Φ v := by
        rw [cycDist_eq ha_lt hlt, cycDist_eq ha_lt hb_lt]; split_ifs <;> omega
      rcases hpair with ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨hsum, hmod⟩ | ⟨rfl, rfl⟩⟩
      · have hdb : (b_i + bitLen Φ v - a_i) % bitLen Φ v = 1 := by
          rw [cycDist_eq ha_lt hb_lt]; split_ifs <;> omega
        simp only [Bool.false_eq_true, ite_false, bitMatch0, bitSplitMate, hdb]
        by_cases hp : idx.val % 2 = 1
        · rw [if_pos (Or.inr ⟨by omega, by have := hdi_par.not.mpr (by omega); omega⟩), cycNext_eq hlt]
          split_ifs <;> (try dsimp only) <;> omega
        · rw [if_neg (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd (hdi_par.mpr (by omega)) (by omega)]),
            cycPrev_eq hlt]
          split_ifs <;> dsimp only <;> omega
      · have hdb : (bitLen Φ v - 1 + bitLen Φ v - 0) % bitLen Φ v = bitLen Φ v - 1 := by
          rw [cycDist_eq ha_lt hb_lt]; split_ifs <;> omega
        simp only [Bool.false_eq_true, ite_false, bitMatch0, bitSplitMate, hdb]
        by_cases hp : idx.val % 2 = 1
        · rw [if_pos (Or.inl ⟨by omega, hdi_par.mpr (by omega)⟩), cycNext_eq hlt]
          (split_ifs <;> dsimp only); omega
        · rw [if_neg (by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd (hdi_par.mp h) (by omega); omega]),
            cycPrev_eq hlt]
          (split_ifs <;> dsimp only); omega
      · have hdb : (b_i + bitLen Φ v - a_i) % bitLen Φ v = 1 := by
          rw [cycDist_eq ha_lt hb_lt]; split_ifs <;> omega
        simp only [ite_true, bitMatch1, bitSplitMate, hdb]
        by_cases hp : idx.val % 2 = 0
        · rw [if_pos (Or.inr ⟨by omega, by have := hdi_par.not.mpr (by omega); omega⟩), cycNext_eq hlt]
          (split_ifs <;> (try dsimp only)); omega
        · rw [if_neg (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd (hdi_par.mpr (by omega)) (by omega)]),
            cycPrev_eq hlt]
          (split_ifs <;> dsimp only); omega
      · have hdb : (0 + bitLen Φ v - 1) % bitLen Φ v = bitLen Φ v - 1 := by
          rw [cycDist_eq ha_lt hb_lt]; split_ifs <;> omega
        simp only [ite_true, bitMatch1, bitSplitMate, hdb]
        by_cases hp : idx.val % 2 = 0
        · rw [if_pos (Or.inl ⟨by omega, hdi_par.mpr (by omega)⟩), cycNext_eq hlt]
          (split_ifs <;> dsimp only); omega
        · rw [if_neg (by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd (hdi_par.mp h) (by omega); omega]),
            cycPrev_eq hlt]
          (split_ifs <;> dsimp only); omega
theorem not_swants_of_first {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {x y : QBFV Φ k} {tl : List (QBFV Φ k)}
    (heq : qbfPref Φ k x = μ.val x :: tl) : ¬ SWants Φ hk μ x y := by
  rintro ⟨_, hgap⟩
  have h1 : qbfRank Φ hk x (μ.val x) = 1 := by
    simpa using qbfRank_pos hk (l1 := []) (l2 := tl) (by simpa using heq)
  rw [h1] at hgap; omega

theorem bit_step_classify {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {a_i b_i : ℕ} {hb : b_i < bitLen Φ req.pid.v}
    {μ : Matching (QBFV Φ k)} {w : QBFV Φ k}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hmode : req.mode = .inOnly ∨ req.mode = .cOnly)
    (hsp : BitSplit Φ k req.pid.v a_i b_i μ)
    (hord : BitOpenOrder Φ req a_i b_i a)
    (hport_end : match req.mode with
      | .inOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp))
      | .cOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))
      | .both => False)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ (bitV Φ k req.pid.v b_i hb) w)
    (h2 : SWants Φ hk μ w (bitV Φ k req.pid.v b_i hb)) :
    (∃ (_ : 2 ≤ b_i), b_i - 1 ≠ a_i ∧ w = bitV Φ k req.pid.v (b_i - 1) (by omega)) ∨
    (req.mode = .cOnly ∧ ∃ (ha : a_i < bitLen Φ req.pid.v) (val : Bool),
      w = bitV Φ k req.pid.v a_i ha ∧
      ((req.pid.kind = .r0 ∧ val = false ∧ a req.pid.v = false ∧ a_i + 1 = b_i ∧ a_i % 2 = 1) ∨
       (req.pid.kind = .r1 ∧ val = true ∧ a req.pid.v = true ∧ a_i + 1 = b_i ∧ a_i % 2 = 0) ∨
       (req.pid.kind = .f01 ∧ val = true ∧ a_i = 1 ∧ b_i = 0) ∨
       (req.pid.kind = .f10 ∧ val = false ∧ a_i = 0 ∧ b_i = bitLen Φ req.pid.v - 1))) ∨
    (∃ (dpid : PortId Φ) (g : PortV → ModV (compileProg Φ)),
      dpid.v = req.pid.v ∧ b_i = portTuNat dpid.kind dpid.slot ∧
      findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g ∧
      w = .inl (.mod (g .c_))) := by
  set v := req.pid.v
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  rcases hsp with ⟨ha_lt, hb_lt, hpar, hmates⟩
  unfold BitOpenOrder at hord; dsimp only at hord
  have hmem : w ∈ bitPref Φ k ⟨v, ⟨b_i, hb⟩⟩ := h1.1
  -- Helper: hitting portVertList .c_ yields disjunct 3
  have hit_c : ∀ (kind : PortKind) (s : ℕ), b_i = portTuNat kind s →
      w ∈ portVertList Φ k v kind s .c_ →
      ∃ (dpid : PortId Φ) (g : PortV → ModV (compileProg Φ)),
        dpid.v = v ∧ b_i = portTuNat dpid.kind dpid.slot ∧
        findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g ∧
        w = .inl (.mod (g .c_)) := by
    intro kind s htu hw
    unfold portVertList at hw
    cases hf : findPort (compileProg Φ) v kind s with
    | none => simp [hf] at hw
    | some g =>
      simp only [hf, List.mem_singleton] at hw
      exact ⟨⟨v, kind, s⟩, g, rfl, htu, hf, hw⟩
  -- Helper: bit 0 paired with f01.inp never swants anything
  have h_b0_f01_not_swants : ∀ (y : QBFV Φ k) (f : PortV → ModV (compileProg Φ)),
      findPort (compileProg Φ) v .f01 0 = some f →
      μ.val (bitV Φ k v 0 (by omega)) = .inl (.mod (f .inp)) →
      ¬ SWants Φ hk μ (bitV Φ k v 0 (by omega)) y := by
    intro y f hf hμ0
    refine not_swants_of_first hk (tl := padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++
        padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) ?_
    rw [hμ0]; simp only [qbfPref, corePref, bitV]; unfold bitPref
    simp [portVertList, hf, List.append_assoc]
  -- Helper: bit (L-1) paired with f10.inp never swants anything
  have h_blast_f10_not_swants : ∀ (y : QBFV Φ k) (f : PortV → ModV (compileProg Φ)),
      findPort (compileProg Φ) v .f10 0 = some f →
      μ.val (bitV Φ k v (bitLen Φ v - 1) (by omega)) = .inl (.mod (f .inp)) →
      ¬ SWants Φ hk μ (bitV Φ k v (bitLen Φ v - 1) (by omega)) y := by
    intro y f hf hμl
    refine not_swants_of_first hk (tl := padBlock Φ k 0 ++
        [bitV Φ k v (bitLen Φ v - 2) (by omega), bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1) ?_
    rw [hμl]; simp only [qbfPref, corePref, bitV]; unfold bitPref; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
    simp [portVertList, hf, List.append_assoc]
  -- Case split on b_i
  by_cases h0 : b_i = 0
  · subst h0
    have hbp : bitPref Φ k ⟨v, ⟨0, hb⟩⟩ =
        portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++
        padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2 := by
      unfold bitPref; simp [bitV]
    rw [hbp] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((hi | hp0) | rfl) | hp1) | rfl) | hc) | hp2
    · exact absurd (by simpa [portTv, bitV] using h2) (portVertList_inp_not_swants hk hacc hpad hi hw_ne)
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
    · -- w = B (L - 1)
      by_cases hla : bitLen Φ v - 1 = a_i
      · rcases hmode with hm | hm
        · rw [hm] at hord hport_end; dsimp only at hord hport_end
          cases hkind : req.pid.kind <;> rw [hkind] at hord hport_end
          · exfalso; rcases hord with ⟨rfl, _⟩; simp [portTvNat] at hla; omega
          · exfalso; rcases hord with ⟨rfl, _⟩
            rcases hport_end with ⟨f, hf, _⟩
            obtain ⟨hsr, _⟩ := findPort_compileProg_read_spec Φ v true req.pid.slot hf
            simp [portTvNat, bitLen] at hla; omega
          · exfalso; rcases hord with ⟨_, h0a, _⟩; omega
          · rcases hport_end with ⟨f, hf, hμf⟩
            have hs0 : req.pid.slot = 0 := findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) req.pid.slot hf
            rw [hs0] at hf hμf
            have htv : portTv Φ k v .f10 0 = bitV Φ k v (bitLen Φ v - 1) (by omega) := by
              unfold portTv bitV; congr 1; congr 1; congr 1; apply Fin.ext; simp [portTvNat, bitLen]
            rw [htv] at hμf
            exact absurd h2 (h_blast_f10_not_swants _ f hf hμf)
        · exfalso; rw [hm] at hord; dsimp only at hord
          cases hkind : req.pid.kind <;> rw [hkind] at hord
          · rcases hord with ⟨rfl, h0b, _⟩; simp [portTvNat] at h0b
          · rcases hord with ⟨rfl, h0b, _⟩; simp [portTvNat] at h0b
          · rcases hord with ⟨_, h1a, _⟩; omega
          · rcases hord with ⟨_, h0a, _⟩; omega
      · -- L - 1 ≠ a_i: μ(B (L-1)) = B (L-2)
        exfalso
        have hbp_l : qbfPref Φ k (bitV Φ k v (bitLen Φ v - 1) (by omega)) =
            (portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++
              [bitV Φ k v (bitLen Φ v - 2) (by omega)]) ++
            [bitV Φ k v 0 (by omega)] ++ [] ++ padBlock Φ k 1 := by
          simp only [qbfPref, corePref, bitV]; unfold bitPref; dsimp only
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; simp [List.append_assoc]
        exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)
          (l1 := portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++ [bitV Φ k v (bitLen Φ v - 2) (by omega)])
          (opt := []) (pads := padBlock Φ k 1) hw_ne
          (by simpa [bitV, List.append_assoc] using hbp_l) (by simp) (fun _ h => mem_padBlock_inr 1 h) h2
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
    · -- w = B 1
      by_cases h1a : 1 = a_i
      · rcases hmode with hm | hm
        · exfalso; rw [hm] at hord; dsimp only at hord
          cases hkind : req.pid.kind <;> rw [hkind] at hord
          · rcases hord with ⟨rfl, _⟩; simp [portTvNat] at h1a
          · rcases hord with ⟨rfl, _⟩; simp [portTvNat] at h1a
          · rcases hord with ⟨_, h0a, _⟩; omega
          · rcases hord with ⟨_, hla, _⟩; simp only [bitLen] at hla; omega
        · rw [hm] at hord; dsimp only at hord
          cases hkind : req.pid.kind <;> rw [hkind] at hord
          · exfalso; rcases hord with ⟨rfl, h0b, _⟩; simp [portTvNat] at h0b
          · exfalso; rcases hord with ⟨rfl, h0b, _⟩; simp [portTvNat] at h0b
          · refine Or.inr (Or.inl ⟨hm, ha_lt, true, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1a.symm, rfl⟩))⟩)
            unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext h1a
          · exfalso; rcases hord with ⟨_, h0a, _⟩; omega
      · -- 1 ≠ a_i: μ(B 1) = B 2, at index 0 of bitPref 1.
        exfalso
        have hmate : bitSplitMate (bitLen Φ v) a_i 0 1 = 2 := by
          have hd_1 : (1 + bitLen Φ v - a_i) % bitLen Φ v = ((0 + bitLen Φ v - a_i) % bitLen Φ v + 1) % bitLen Φ v := by
            simpa using cycDist_next (by omega : 2 ≤ bitLen Φ v) ha_lt (by omega : 0 < bitLen Φ v)
          have hpar_0 : (0 + bitLen Φ v - a_i) % bitLen Φ v % 2 = 1 :=
            (cycDist_props hLeven ha_lt (by omega)).2.2.mpr hpar
          have h0_lt_L1 : (0 + bitLen Φ v - a_i) % bitLen Φ v < bitLen Φ v - 1 := by
            rw [cycDist_eq ha_lt (by omega)]; split_ifs <;> omega
          unfold bitSplitMate; dsimp only
          rw [hd_1, Nat.mod_eq_of_lt (by omega), if_pos (Or.inr ⟨by omega, by omega⟩),
            cycNext_eq (by omega), if_pos (by omega)]
        have h1ne0 : (1 : ℕ) ≠ 0 := by omega
        have hμ1 : μ.val (bitV Φ k v 1 (by omega)) = bitV Φ k v 2 (by omega) := by
          have h1 := hmates ⟨1, by omega⟩ h1a h1ne0
          simpa [bitV, hmate] using h1
        exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++
            padBlock Φ k 1 ++ portVertList Φ k v .f01 0 .c_ ++ padBlock Φ k 2)
          (by rw [hμ1]; simp only [qbfPref, corePref, bitV]; unfold bitPref; simp [List.append_assoc]) h2
    · exact Or.inr (Or.inr (hit_c .f10 0 (by simp [portTuNat]) hc))
    · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 2 hp2)
  · by_cases h1b : b_i = 1
    · subst h1b
      have hbp : bitPref Φ k ⟨v, ⟨1, hb⟩⟩ =
          [bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++
          padBlock Φ k 1 ++ portVertList Φ k v .f01 0 .c_ ++ padBlock Φ k 2 := by
        unfold bitPref; simp [bitV]
      rw [hbp] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((rfl | hp0) | rfl) | hp1) | hc) | hp2
      · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := 2) (by omega) (by omega) hw_ne)
      · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
      · -- w = B 0: always impossible (either f01.inp at index 0, or near end of bitPref 0).
        exfalso
        exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨0, by omega⟩⟩)
          (l1 := portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1)
          (opt := portVertList Φ k v .f10 0 .c_) (pads := padBlock Φ k 2) hw_ne
          (by
            have hbp0 : qbfPref Φ k (.inl (.bit ⟨v, ⟨0, by omega⟩⟩)) =
                (portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
                  [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1) ++
                bitV Φ k v 1 (by omega) :: (portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2) := by
              simp only [qbfPref, corePref]; unfold bitPref; simp [bitV, List.append_assoc]
            simpa [List.append_assoc] using hbp0)
          (portVertList_length_le Φ k v .f10 0 .c_) (fun _ h => mem_padBlock_inr 2 h) h2
      · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
      · exact Or.inr (Or.inr (hit_c .f01 0 (by simp [portTuNat]) hc))
      · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 2 hp2)
    · -- 2 ≤ b_i
      have hb2 : 2 ≤ b_i := by omega
      have handle_prev : w = bitV Φ k v (b_i - 1) (by omega) →
          (∃ (_ : 2 ≤ b_i), b_i - 1 ≠ a_i ∧ w = bitV Φ k v (b_i - 1) (by omega)) ∨
          (req.mode = .cOnly ∧ ∃ (ha : a_i < bitLen Φ v) (val : Bool),
            w = bitV Φ k v a_i ha ∧
            ((req.pid.kind = .r0 ∧ val = false ∧ a v = false ∧ a_i + 1 = b_i ∧ a_i % 2 = 1) ∨
             (req.pid.kind = .r1 ∧ val = true ∧ a v = true ∧ a_i + 1 = b_i ∧ a_i % 2 = 0) ∨
             (req.pid.kind = .f01 ∧ val = true ∧ a_i = 1 ∧ b_i = 0) ∨
             (req.pid.kind = .f10 ∧ val = false ∧ a_i = 0 ∧ b_i = bitLen Φ v - 1))) := by
        intro hw_eq
        by_cases hpa : b_i - 1 = a_i
        · rcases hmode with hm | hm
          · exfalso; rw [hm] at hord; dsimp only at hord
            cases hkind : req.pid.kind <;> rw [hkind] at hord
            · rcases hord with ⟨rfl, hlt, _⟩; omega
            · rcases hord with ⟨rfl, hlt, _⟩; omega
            · rcases hord with ⟨_, h0a, _⟩; omega
            · rcases hord with ⟨_, hla, _⟩; omega
          · rw [hm] at hord; dsimp only at hord
            cases hkind : req.pid.kind <;> rw [hkind] at hord
            · rcases hord with ⟨haeq, hbv, hav⟩
              refine Or.inr ⟨hm, ha_lt, false, ?_, Or.inl ⟨rfl, rfl, hav, by omega, by rw [haeq]; simp [portTuNat]; omega⟩⟩
              rw [hw_eq]; unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext hpa
            · rcases hord with ⟨haeq, hbv, hav⟩
              refine Or.inr ⟨hm, ha_lt, true, ?_, Or.inr (Or.inl ⟨rfl, rfl, hav, by omega, by rw [haeq]; simp [portTuNat]; omega⟩)⟩
              rw [hw_eq]; unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext hpa
            · exfalso; rcases hord with ⟨_, _, hb0⟩; omega
            · exfalso; rcases hord with ⟨_, h0a, _⟩; omega
        · exact Or.inl ⟨hb2, hpa, hw_eq⟩
      by_cases hlast : b_i = bitLen Φ v - 1
      · subst hlast
        have hbp : bitPref Φ k ⟨v, ⟨bitLen Φ v - 1, hb⟩⟩ =
            portVertList Φ k v .f10 0 .inp ++ padBlock Φ k 0 ++
            [bitV Φ k v (bitLen Φ v - 2) (by omega), bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1 := by
          unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
        rw [hbp] at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((hi | hp0) | (rfl | rfl)) | hp1
        · have htv : bitV Φ k v (bitLen Φ v - 1) hb = portTv Φ k v .f10 0 := by
            unfold bitV portTv; congr 1; congr 1; congr 1; apply Fin.ext; simp [portTvNat, bitLen]
          rw [htv] at h2
          exact absurd h2 (portVertList_inp_not_swants hk hacc hpad hi hw_ne)
        · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
        · rcases handle_prev rfl with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · -- w = B 0 when b_i = L - 1
          rcases hmode with hm | hm
          · exfalso; rw [hm] at hord hport_end; dsimp only at hord hport_end
            cases hkind : req.pid.kind <;> rw [hkind] at hord hport_end
            · rcases hord with ⟨rfl, hlt, _⟩
              rcases hport_end with ⟨f, hf, _⟩
              obtain ⟨hsr, _⟩ := findPort_compileProg_read_spec Φ v false req.pid.slot hf
              simp [portTvNat, bitLen] at hlt; omega
            · rcases hord with ⟨rfl, hlt, _⟩
              rcases hport_end with ⟨f, hf, _⟩
              obtain ⟨hsr, _⟩ := findPort_compileProg_read_spec Φ v true req.pid.slot hf
              simp [portTvNat, bitLen] at hlt; omega
            · rcases hport_end with ⟨f, hf, hμf⟩
              have hs0 : req.pid.slot = 0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) req.pid.slot hf
              rw [hs0] at hf hμf
              have htv : portTv Φ k v .f01 0 = bitV Φ k v 0 (by omega) := by simp [portTv, portTvNat, bitV]
              rw [htv] at hμf
              exact h_b0_f01_not_swants _ f hf hμf h2
            · rcases hord with ⟨_, hla, _⟩; omega
          · rw [hm] at hord; dsimp only at hord
            cases hkind : req.pid.kind <;> rw [hkind] at hord
            · exfalso; rcases hord with ⟨_, hbv, _⟩
              simp [portTvNat] at hbv; omega
            · exfalso; rcases hord with ⟨_, hbv, _⟩
              rw [hm] at hport_end; dsimp only at hport_end; rw [hkind] at hport_end
              rcases hport_end with ⟨f, hf, _⟩
              obtain ⟨hsr, _⟩ := findPort_compileProg_read_spec Φ v true req.pid.slot hf
              simp [portTvNat, bitLen] at hbv; omega
            · exfalso; rcases hord with ⟨_, _, hb0⟩; omega
            · rcases hord with ⟨_, h0a, _⟩
              refine Or.inr (Or.inl ⟨hm, ha_lt, false, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h0a, rfl⟩))⟩)
              unfold bitV; congr 1; congr 1; congr 1; exact Fin.ext h0a.symm
        · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
      · -- 2 ≤ b_i < L - 1
        unfold bitPref at hmem; dsimp only at hmem
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hlast] at hmem
        by_cases hge : 3 ≤ b_i
        · rw [dif_pos hge] at hmem
          by_cases hs : (b_i - 3) / 4 < numReads Φ v
          · rw [dif_pos hs] at hmem
            set s := (b_i - 3) / 4
            set pol := ((bitReads Φ v)[s]'hs).pol
            set kind : PortKind := if pol then .r1 else .r0
            by_cases hc1 : (pol = false ∧ (b_i - 3) % 4 = 0) ∨ (pol = true ∧ (b_i - 3) % 4 = 1)
            · rw [if_pos hc1] at hmem
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((rfl | hp0) | rfl) | hc) | hp1
              · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := b_i + 1) (by omega) (by omega) hw_ne)
              · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
              · rcases handle_prev rfl with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
              · have htu : b_i = portTuNat kind s := by
                  rcases hc1 with ⟨hp, ho⟩ | ⟨hp, ho⟩ <;> simp [kind, hp, portTuNat] <;> omega
                exact Or.inr (Or.inr (hit_c kind s htu hc))
              · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
            · rw [if_neg hc1] at hmem
              by_cases hc2 : (pol = false ∧ (b_i - 3) % 4 = 1) ∨ (pol = true ∧ (b_i - 3) % 4 = 2)
              · rw [if_pos hc2] at hmem
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with ((((rfl | hp0) | hi) | hp1) | rfl) | hp2
                · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := b_i + 1) (by omega) (by omega) hw_ne)
                · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
                · have htv : bitV Φ k v b_i hb = portTv Φ k v kind s := by
                    unfold bitV portTv; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
                    have hs_def : s = (b_i - 3) / 4 := rfl
                    rcases hc2 with ⟨hp, ho⟩ | ⟨hp, ho⟩
                    · simp only [kind, hp, Bool.false_eq_true, ite_false, portTvNat, hs_def]
                      rw [Nat.mod_eq_of_lt (by simp [bitLen]; omega)]; omega
                    · simp only [kind, hp, ite_true, portTvNat, hs_def]
                      rw [Nat.mod_eq_of_lt (by simp [bitLen]; omega)]; omega
                  rw [htv] at h2
                  exact absurd h2 (portVertList_inp_not_swants hk hacc hpad hi hw_ne)
                · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
                · rcases handle_prev rfl with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
                · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 2 hp2)
              · rw [if_neg hc2] at hmem
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with ((rfl | hp0) | rfl) | hp1
                · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := b_i + 1) (by omega) (by omega) hw_ne)
                · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
                · rcases handle_prev rfl with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
                · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
          · rw [dif_neg hs] at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with ((rfl | hp0) | rfl) | hp1
            · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := b_i + 1) (by omega) (by omega) hw_ne)
            · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
            · rcases handle_prev rfl with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
            · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
        · rw [dif_neg hge] at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((rfl | hp0) | rfl) | hp1
          · exact absurd h2 (bit_not_swants_prev hk hacc hpad v (i := b_i + 1) (by omega) (by omega) hw_ne)
          · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 0 hp0)
          · rcases handle_prev rfl with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
          · exact absurd h2 (not_swants_of_mem_padBlock hk hpad 1 hp1)
theorem portCoreGeom_inBit_to_hSing {Φ : QBF} {k : ℕ}
    {tv tu : QBFV Φ k} {lift : PortV → QBFV Φ k} (hinj : Function.Injective lift)
    (htu_disj : ∀ pv, lift pv ≠ tu) (_htv_disj : ∀ pv, lift pv ≠ tv)
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hgeom : PortCoreGeom tv tu lift .inBit τ μ)
    (htu : μ.val tu = tu) (hne : tu ≠ lift .c_) (hneq : μ.val tu ≠ lift .c_) :
    PortCoreGeom tv tu lift .hSing (lift .h) (blockingMove μ hne hneq) := by
  rcases hgeom with ⟨hsx, hinv, hhc, heq, htin, htq⟩
  have hch : μ.val (lift .c_) = lift .h := match_symm hhc
  have hfr : ∀ pv : PortV, pv ≠ .c_ → pv ≠ .h → (blockingMove μ hne hneq).val (lift pv) = μ.val (lift pv) :=
    fun pv ha hb => blockingMove_apply_other' μ htu hne hneq (htu_disj pv)
      (fun h => ha (hinj h)) (by rw [hch]; exact fun h => hb (hinj h))
  have hne_ch : μ.val (lift .c_) ≠ lift .c_ := by rw [hch]; exact fun h => by cases hinj h
  refine ⟨rfl, by rw [← hch]; exact blockingMove_apply_old μ htu hne hneq hne_ch,
    by rw [hfr .s (by intro h; cases h) (by intro h; cases h), hsx],
    by rw [hfr .inp (by intro h; cases h) (by intro h; cases h), hinv],
    blockingMove_apply_right μ hne hneq,
    by rw [hfr .e (by intro h; cases h) (by intro h; cases h), heq],
    ⟨by rw [hfr (.tin .d) (by intro h; cases h) (by intro h; cases h), htin.1],
     by rw [hfr (.tin .b) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
    ⟨by rw [hfr (.tq .d) (by intro h; cases h) (by intro h; cases h), htq.1],
     by rw [hfr (.tq .b) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩

theorem portCoreGeom_cBit_to_cSing {Φ : QBF} {k : ℕ}
    {tv tu b_v : QBFV Φ k} {lift : PortV → QBFV Φ k} (hinj : Function.Injective lift)
    (hb_disj : ∀ pv, lift pv ≠ b_v) (htu_disj : ∀ pv, lift pv ≠ tu)
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hgeom : PortCoreGeom tv tu lift .cBit τ μ)
    (hb : μ.val b_v = b_v) (hne : b_v ≠ tu) (hneq : μ.val b_v ≠ tu) :
    PortCoreGeom tv tu lift .cSing (lift .c_) (blockingMove μ hne hneq) := by
  rcases hgeom with ⟨hqs, hxin, hctu, hhe, htin, htq⟩
  have htuc : μ.val tu = lift .c_ := match_symm hctu
  have hfr : ∀ pv : PortV, pv ≠ .c_ → (blockingMove μ hne hneq).val (lift pv) = μ.val (lift pv) :=
    fun pv ha => blockingMove_apply_other' μ hb hne hneq (hb_disj pv) (htu_disj pv)
      (by rw [htuc]; exact fun h => ha (hinj h))
  have hne_tu : μ.val tu ≠ tu := by rw [htuc]; exact htu_disj .c_
  refine ⟨rfl, by rw [← htuc]; exact blockingMove_apply_old μ hb hne hneq hne_tu,
    by rw [hfr .q (by intro h; cases h), hqs],
    by rw [hfr .x (by intro h; cases h), hxin],
    by rw [hfr .h (by intro h; cases h), hhe],
    ⟨by rw [hfr (.tin .d) (by intro h; cases h), htin.1],
     by rw [hfr (.tin .b) (by intro h; cases h), htin.2]⟩,
    ⟨by rw [hfr (.tq .d) (by intro h; cases h), htq.1],
     by rw [hfr (.tq .b) (by intro h; cases h), htq.2]⟩⟩
theorem invAt_bit_step_cascade {Φ : QBF} {k : ℕ}
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {a_i b_i : ℕ}
    {hb : b_i < bitLen Φ req.pid.v} {μ : Matching (QBFV Φ k)}
    (hmode : req.mode = .inOnly ∨ req.mode = .cOnly)
    (hroot : RootInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hbit : BitInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hsp : BitSplit Φ k req.pid.v a_i b_i μ)
    (hord : BitOpenOrder Φ req a_i b_i a)
    (hport_end : match req.mode with
      | .inOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp))
      | .cOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))
      | .both => False)
    (hτ : μ.val (bitV Φ k req.pid.v b_i hb) = bitV Φ k req.pid.v b_i hb)
    (hb2 : 2 ≤ b_i) (hpa : b_i - 1 ≠ a_i)
    (hne : bitV Φ k req.pid.v b_i hb ≠ bitV Φ k req.pid.v (b_i - 1) (by omega))
    (hneq : μ.val (bitV Φ k req.pid.v b_i hb) ≠ bitV Φ k req.pid.v (b_i - 1) (by omega))
    (hpad' : PadsPaired Φ k (blockingMove μ hne hneq)) :
    Inv Φ k (blockingMove μ hne hneq) := by
  set v := req.pid.v
  obtain ⟨_, hsp', hτ', hfr⟩ := bitSplit_cascade_down hsp hτ hb2 hpa hne hneq
  have hfr_nb : ∀ z : QBFV Φ k, (∀ idx : Fin (bitLen Φ v), z ≠ .inl (.bit ⟨v, idx⟩)) →
      (blockingMove μ hne hneq).val z = μ.val z :=
    fun z hz => hfr z (hz _) (hz _) (hz _)
  have hfr_mod : ∀ u : ModV (compileProg Φ), (blockingMove μ hne hneq).val (.inl (.mod u)) = μ.val (.inl (.mod u)) :=
    fun u => hfr_nb _ (fun _ h => by cases h)
  have hfr_root : ∀ r : RootV, (blockingMove μ hne hneq).val (.inl (.root r)) = μ.val (.inl (.root r)) :=
    fun r => hfr_nb _ (fun _ h => by cases h)
  have hne_both : req.mode ≠ .both := by rcases hmode with h | h <;> rw [h] <;> intro hc <;> cases hc

  have hord' : BitOpenOrder Φ req a_i (b_i - 2) a := by
    rcases req with ⟨⟨rv, rk, rs⟩, rmode⟩
    unfold BitOpenOrder at hord ⊢; dsimp only at hord hmode ⊢
    rcases hmode with rfl | rfl <;> dsimp only at hord ⊢
    · cases rk
      · exact ⟨hord.1, by omega, hord.2.2⟩
      · exact ⟨hord.1, by omega, hord.2.2⟩
      · exact ⟨hord.1, hord.2.1, by omega⟩
      · exact ⟨hord.1, hord.2.1, by omega⟩
    · cases rk
      · rcases hord with ⟨rfl, rfl, _⟩; simp [portTuNat, portTvNat] at hpa
      · rcases hord with ⟨rfl, rfl, _⟩; simp [portTuNat, portTvNat] at hpa
      · rcases hord with ⟨_, _, hb0⟩; omega
      · exact ⟨hord.1, hord.2.1, by omega⟩
  have hba_ne : ∀ (ha : a_i < bitLen Φ v),
      (blockingMove μ hne hneq).val (bitV Φ k v a_i ha) = μ.val (bitV Φ k v a_i ha) := by
    intro ha
    have hpar := hsp.2.2.1
    refine hfr _ ?_ ?_ ?_
    · intro h; unfold bitV at h; injection h with h; injection h with h
      have := congrArg (fun s => s.2.val) h; dsimp only at this; omega
    · intro h; unfold bitV at h; injection h with h; injection h with h
      have := congrArg (fun s => s.2.val) h; dsimp only at this; omega
    · intro h; unfold bitV at h; injection h with h; injection h with h
      have := congrArg (fun s => s.2.val) h; dsimp only at this; omega
  have hroot' : RootInv Φ k a (some req) none (bitV Φ k v (b_i - 2) (by omega)) (blockingMove μ hne hneq) := by
    rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
    · cases h1.2.1
    · cases h2.2.1
    · cases h3.2.1
    · cases h4.2.1
    · rcases h5 with ⟨hs, hm, hf, a0, hma⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_root, hs], by rw [hfr_root, hm],
        by rw [hfr_root, hf], a0, modActive_congr_bit (compileProg Φ) (Or.inl ⟨rfl, rfl⟩) hne_both hfr_mod hma⟩))))
    · rcases h6 with ⟨hm, hr, hf, a0, hmu⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hfr_root, hm], by rw [hfr_root, hr],
        by rw [hfr_root, hf], a0, modUnwind_congr_bit (compileProg Φ) hne_both hfr_mod hmu⟩))))
  have hbit' : BitInv Φ k a (some req) none (bitV Φ k v (b_i - 2) (by omega)) (blockingMove μ hne hneq) := by
    refine ⟨(fun h => by cases h), fun v' => ?_⟩
    dsimp only
    by_cases hv : v = v'
    · subst hv; rw [if_pos rfl]
      refine ⟨a_i, b_i - 2, by omega, hsp', hord', ?_⟩
      rcases hmode with hm | hm <;> rw [hm] at hport_end ⊢ <;> dsimp only at hport_end ⊢
      · rcases hport_end with ⟨f, hf, hμf⟩
        have htv_eq : portTv Φ k v req.pid.kind req.pid.slot = bitV Φ k v a_i hsp.1 := by
          unfold portTv bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
          unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
          rw [← hord.1, Nat.mod_eq_of_lt hsp.1]
        exact ⟨⟨f, hf, by rw [htv_eq, hba_ne hsp.1, ← htv_eq, hμf]⟩, Or.inl ⟨rfl, rfl, hτ'⟩⟩
      · rcases hport_end with ⟨f, hf, hμf⟩
        have htu_eq : portTu Φ k v req.pid.kind req.pid.slot = bitV Φ k v a_i hsp.1 := by
          unfold portTu bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
          unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
          rw [← hord.1, Nat.mod_eq_of_lt hsp.1]
        exact ⟨⟨f, hf, by rw [htu_eq, hba_ne hsp.1, ← htu_eq, hμf]⟩, Or.inl ⟨rfl, rfl, hτ'⟩⟩
    · rw [if_neg hv]
      have hcl := hbit.2 v'; dsimp only at hcl; rw [if_neg hv] at hcl
      intro idx
      rw [hfr_nb _ (fun _ h => hv (by injection h with h; injection h with h; exact (congrArg Sigma.fst h).symm))]
      exact hcl idx
  exact ⟨a, some req, none, bitV Φ k v (b_i - 2) (by omega), hpad', hroot', hbit'⟩
theorem invAt_bit_step_close {Φ : QBF} {k : ℕ}
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {a_i b_i : ℕ}
    {ha : a_i < bitLen Φ req.pid.v} {hb : b_i < bitLen Φ req.pid.v}
    {val : Bool} {μ : Matching (QBFV Φ k)}
    (hm : req.mode = .cOnly)
    (hroot : RootInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hbit : BitInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hsp : BitSplit Φ k req.pid.v a_i b_i μ)
    (hord : BitOpenOrder Φ req a_i b_i a)
    {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f)
    (hμf : μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_)))
    (hτ : μ.val (bitV Φ k req.pid.v b_i hb) = bitV Φ k req.pid.v b_i hb)
    (hcase : (req.pid.kind = .r0 ∧ val = false ∧ a req.pid.v = false ∧ a_i + 1 = b_i ∧ a_i % 2 = 1) ∨
      (req.pid.kind = .r1 ∧ val = true ∧ a req.pid.v = true ∧ a_i + 1 = b_i ∧ a_i % 2 = 0) ∨
      (req.pid.kind = .f01 ∧ val = true ∧ a_i = 1 ∧ b_i = 0) ∨
      (req.pid.kind = .f10 ∧ val = false ∧ a_i = 0 ∧ b_i = bitLen Φ req.pid.v - 1))
    (hne : bitV Φ k req.pid.v b_i hb ≠ bitV Φ k req.pid.v a_i ha)
    (hneq : μ.val (bitV Φ k req.pid.v b_i hb) ≠ bitV Φ k req.pid.v a_i ha)
    (hpad' : PadsPaired Φ k (blockingMove μ hne hneq)) :
    Inv Φ k (blockingMove μ hne hneq) := by
  set v := req.pid.v
  have hpair : (val = false ∧ ((a_i + 1 = b_i ∧ a_i % 2 = 1) ∨ (a_i = 0 ∧ b_i = bitLen Φ v - 1))) ∨
      (val = true ∧ ((a_i + 1 = b_i ∧ a_i % 2 = 0) ∨ (a_i = 1 ∧ b_i = 0))) := by
    rcases hcase with ⟨_, rfl, _, h1, h2⟩ | ⟨_, rfl, _, h1, h2⟩ | ⟨_, rfl, h1, h2⟩ | ⟨_, rfl, h1, h2⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨rfl, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨h1, h2⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨h1, h2⟩⟩
  have hcl_v : BitClosed Φ k v val (blockingMove μ hne hneq) :=
    bitSplit_close_to_closed hsp hτ hpair hne hneq
  have htu_eq : portTu Φ k v req.pid.kind req.pid.slot = bitV Φ k v a_i ha := by
    unfold portTu bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
    unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
    rw [← hord.1, Nat.mod_eq_of_lt ha]
  have hμa : μ.val (bitV Φ k v a_i ha) = .inl (.mod (f .c_)) := by rw [← htu_eq]; exact hμf
  have hfr : ∀ z : QBFV Φ k, z ≠ bitV Φ k v b_i hb → z ≠ bitV Φ k v a_i ha →
      z ≠ .inl (.mod (f .c_)) → (blockingMove μ hne hneq).val z = μ.val z :=
    fun z h1 h2 h3 => blockingMove_apply_other' μ hτ hne hneq h1 h2 (by rw [hμa]; exact h3)
  have hfr_mod : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) →
      (blockingMove μ hne hneq).val (.inl (.mod u)) = μ.val (.inl (.mod u)) :=
    fun u hu => hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h)
      (fun h => hu .c_ (by injection h with h; injection h))
  have hfr_root : ∀ r : RootV, (blockingMove μ hne hneq).val (.inl (.root r)) = μ.val (.inl (.root r)) :=
    fun r => hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h) (by intro h; cases h)
  have hinj_f : Function.Injective (fun pv => (.inl (.mod (f pv)) : QBFV Φ k)) := fun p1 p2 h =>
    findPort_injective (compileProg Φ) v req.pid.kind req.pid.slot hf (by injection h with h; injection h)
  set a' : Fin Φ.qprefix.length → Bool := Function.update a v val
  have ha'_rel : a' = a ∨ (req.pid.kind = .f01 ∧ req.pid.slot = 0 ∧ a' = Function.update a v true) ∨
      (req.pid.kind = .f10 ∧ req.pid.slot = 0 ∧ a' = Function.update a v false) := by
    rcases hcase with ⟨hk0, rfl, hav, _, _⟩ | ⟨hk1, rfl, hav, _, _⟩ | ⟨hk2, rfl, _, _⟩ | ⟨hk3, rfl, _, _⟩
    · exact Or.inl (by funext w; simp only [a', Function.update]; split_ifs with h <;> [subst h; rfl]; exact hav.symm)
    · exact Or.inl (by funext w; simp only [a', Function.update]; split_ifs with h <;> [subst h; rfl]; exact hav.symm)
    · exact Or.inr (Or.inl ⟨hk2, findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) req.pid.slot (by rwa [hk2] at hf), rfl⟩)
    · exact Or.inr (Or.inr ⟨hk3, findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) req.pid.slot (by rwa [hk3] at hf), rfl⟩)
  -- PortActive step: .cBit → .cSing (br = some req → none, τ → f .c_, a → a')
  have hpa_step : ∀ c' a_in',
      PortActive Φ k v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a (some req)
        (bitV Φ k v b_i hb) μ →
      PortActive Φ k v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (f pv))) none a_in' a' none
        (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
    intro c' a_in' hpa
    rcases hpa with ⟨hent, h1 | ⟨hd, pk, hgeom, hsem, hbr, _⟩⟩
    · cases h1.2.1
    · have hpk : pk = .cBit := by
        cases pk <;> simp [PortCoreKind.bitReq] at hbr
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · rfl
      subst hpk
      have hgeom' : PortCoreGeom (portTv Φ k v req.pid.kind req.pid.slot)
          (portTu Φ k v req.pid.kind req.pid.slot) (fun pv => .inl (.mod (f pv))) .cSing
          (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
        rw [htu_eq] at hgeom ⊢
        exact portCoreGeom_cBit_to_cSing hinj_f
          (fun _ h => by unfold bitV at h; cases h) (fun _ h => by unfold bitV at h; cases h)
          hgeom hτ hne hneq
      have hsem' : PortCoreSem v req.pid.kind .cSing a_in' a' := by
        simp only [PortCoreSem] at hsem ⊢
        rcases hcase with ⟨hk0, rfl, hav, _, _⟩ | ⟨hk1, rfl, hav, _, _⟩ | ⟨hk2, rfl, _, _⟩ | ⟨hk3, rfl, _, _⟩
        · rw [hk0] at hsem ⊢
          have heq : a' = a := by funext w; simp only [a', Function.update]; split_ifs with h <;> [subst h; rfl]; exact hav.symm
          rw [heq]; exact hsem
        · rw [hk1] at hsem ⊢
          have heq : a' = a := by funext w; simp only [a', Function.update]; split_ifs with h <;> [subst h; rfl]; exact hav.symm
          rw [heq]; exact hsem
        · rw [hk2] at hsem ⊢
          funext w; simp only [a', Function.update]; split_ifs with hw
          · rfl
          · exact hsem w hw
        · rw [hk3] at hsem ⊢
          funext w; simp only [a', Function.update]; split_ifs with hw
          · rfl
          · exact hsem w hw
      refine ⟨by rw [hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h)
          (fun h => by cases hinj_f h), hent],
        Or.inr ⟨by rw [hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h)
          (fun h => by cases hinj_f h), hd], .cSing, hgeom', hsem', rfl, fun _ => rfl⟩⟩
  -- PortUnwind step: .cBit → .cSing (and a' = a since ModSound already holds).
  have hpu_step : ∀ ret' a_in',
      PortUnwind Φ k v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (f pv))) none a_in' a (some req)
        (bitV Φ k v b_i hb) μ →
      a' = a ∧ PortUnwind Φ k v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (f pv))) none a_in' a none
        (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
    intro ret' a_in' hpu
    rcases hpu with ⟨hms, hout, h1 | h2 | ⟨hd, pk, hgeom, hbr, _⟩⟩
    · cases h1.2.1
    · cases h2.2.1
    · have hpk : pk = .cBit := by
        cases pk <;> simp [PortCoreKind.bitReq] at hbr
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
        · rfl
      subst hpk
      have haa : a' = a := by
        funext w; simp only [a', Function.update]; split_ifs with h
        · subst h
          rcases hcase with ⟨hk0, rfl, hav, _, _⟩ | ⟨hk1, rfl, hav, _, _⟩ | ⟨hk2, rfl, _, _⟩ | ⟨hk3, rfl, _, _⟩
          · exact hav.symm
          · exact hav.symm
          · rw [hk2] at hms; simp only [ModSound] at hms; rw [hms]; simp
          · rw [hk3] at hms; simp only [ModSound] at hms; rw [hms]; simp
        · rfl
      have hgeom' : PortCoreGeom (portTv Φ k v req.pid.kind req.pid.slot)
          (portTu Φ k v req.pid.kind req.pid.slot) (fun pv => .inl (.mod (f pv))) .cSing
          (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
        rw [htu_eq] at hgeom ⊢
        exact portCoreGeom_cBit_to_cSing hinj_f
          (fun _ h => by unfold bitV at h; cases h) (fun _ h => by unfold bitV at h; cases h)
          hgeom hτ hne hneq
      exact ⟨haa, hms, by rw [hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h)
          (fun h => by cases hinj_f h), hout],
        Or.inr (Or.inr ⟨by rw [hfr _ (by unfold bitV; intro h; cases h) (by unfold bitV; intro h; cases h)
          (fun h => by cases hinj_f h), hd], .cSing, hgeom', rfl, fun _ => rfl⟩)⟩
  have hroot' : RootInv Φ k a' none none (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
    rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
    · cases h1.2.1
    · cases h2.2.1
    · cases h3.2.1
    · cases h4.2.1
    · rcases h5 with ⟨hs, hm', hf', a0, hma⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_root, hs], by rw [hfr_root, hm'],
        by rw [hfr_root, hf'], a0,
        modActive_step_on_req (compileProg Φ) (modEmb_compileProg Φ k) hf ha'_rel hfr_mod hpa_step hpu_step hma⟩))))
    · rcases h6 with ⟨hm', hr, hf', a0, hmu⟩
      obtain ⟨_, hmu'⟩ := modUnwind_step_on_req (compileProg Φ) (modEmb_compileProg Φ k) hf hpu_step hmu
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hfr_root, hm'], by rw [hfr_root, hr],
        by rw [hfr_root, hf'], a0, hmu'⟩))))
  have hbit' : BitInv Φ k a' none none (.inl (.mod (f .c_))) (blockingMove μ hne hneq) := by
    refine ⟨fun _ => rfl, fun v' => ?_⟩
    dsimp only
    by_cases hv : v' = v
    · subst hv; simpa [a'] using hcl_v
    · have hcl := hbit.2 v'; dsimp only at hcl; rw [if_neg (Ne.symm hv)] at hcl
      have hav' : a' v' = a v' := by simp [a', hv]
      rw [hav']; intro idx
      rw [hfr _ (fun h => hv (by unfold bitV at h; injection h with h; injection h with h; exact congrArg Sigma.fst h))
        (fun h => hv (by unfold bitV at h; injection h with h; injection h with h; exact congrArg Sigma.fst h))
        (by intro h; cases h)]
      exact hcl idx
  exact ⟨a', none, none, .inl (.mod (f .c_)), hpad', hroot', hbit'⟩
theorem findPort_modUnwind_br_eq_pid {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    {ret : QBFV Φ k} {lift : ModV M → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hu : ModUnwind Φ k M ret lift div a_in a (some req) τ μ)
    {dpid : PortId Φ} {g : PortV → ModV M}
    (hg : findPort M dpid.v dpid.kind dpid.slot = some g) :
    dpid = req.pid := by
  cases M with
  | noop => cases hu.2.1
  | fail => exact hu.elim
  | port vp kp sp =>
    simp only [findPort] at hg; split_ifs at hg with hp
    have hreq := portUnwind_br_pid hu
    rcases hp with ⟨h1, h2, h3⟩; rcases dpid with ⟨dv, dk, ds⟩
    dsimp only at h1 h2 h3; subst h1 h2 h3; exact hreq.symm
  | seq2 _ _ => cases hu.2.1
  | choice _ _ => cases hu.2.1
  | forallVar _ _ _ _ => cases hu.2.1
theorem invAt_bit_step_hit_c {Φ : QBF} {k : ℕ}
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {a_i b_i : ℕ}
    {hb : b_i < bitLen Φ req.pid.v} {μ : Matching (QBFV Φ k)}
    (hmode : req.mode = .inOnly ∨ req.mode = .cOnly)
    (hroot : RootInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hbit : BitInv Φ k a (some req) none (bitV Φ k req.pid.v b_i hb) μ)
    (hsp : BitSplit Φ k req.pid.v a_i b_i μ)
    (hord : BitOpenOrder Φ req a_i b_i a)
    (hport_end : match req.mode with
      | .inOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp))
      | .cOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
          μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))
      | .both => False)
    (hτ : μ.val (bitV Φ k req.pid.v b_i hb) = bitV Φ k req.pid.v b_i hb)
    {dpid : PortId Φ} {g : PortV → ModV (compileProg Φ)}
    (hdv : dpid.v = req.pid.v) (htu_b : b_i = portTuNat dpid.kind dpid.slot)
    (hg : findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g)
    (hne : bitV Φ k req.pid.v b_i hb ≠ .inl (.mod (g .c_)))
    (hneq : μ.val (bitV Φ k req.pid.v b_i hb) ≠ .inl (.mod (g .c_)))
    (hpad' : PadsPaired Φ k (blockingMove μ hne hneq)) :
    Inv Φ k (blockingMove μ hne hneq) := by
  set v := req.pid.v
  have hinj_g : Function.Injective (fun pv => (.inl (.mod (g pv)) : QBFV Φ k)) := fun p1 p2 h =>
    findPort_injective (compileProg Φ) dpid.v dpid.kind dpid.slot hg (by injection h with h; injection h)
  have htu_eq : portTu Φ k dpid.v dpid.kind dpid.slot = bitV Φ k v b_i hb := by
    unfold portTu bitV; congr 1; congr 1
    rcases dpid with ⟨dv, dk, ds⟩; dsimp only at hdv htu_b ⊢; subst hdv
    congr 1; apply Fin.ext; dsimp only; rw [← htu_b, Nat.mod_eq_of_lt hb]
  -- Extract μ(g .c_) = g .h from RootInv via findPort_mod*_of_br_some
  have hg_info : (req.pid = dpid ∧ (req.mode = .inOnly → μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)))) ∨
      PortRestState (fun pv => .inl (.mod (g pv))) μ := by
    have hpqd_iff : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) none
        (bitV Φ k v b_i hb) μ ↔ PortRestState (fun pv => .inl (.mod (g pv))) μ := by
      simp [PortQuietDiv]
    rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
    · cases h1.2.1
    · cases h2.2.1
    · cases h3.2.1
    · cases h4.2.1
    · rcases h5 with ⟨_, _, _, a0, hma⟩
      rcases findPort_modActive_of_br_some (compileProg Φ) hma hg with h | h
      · exact Or.inl h
      · exact Or.inr (hpqd_iff.mp h)
    · rcases h6 with ⟨_, _, _, a0, hmu⟩
      rcases findPort_modUnwind_of_br_some (compileProg Φ) hmu hg with h | h
      · exact Or.inl h
      · exact Or.inr (hpqd_iff.mp h)
  by_cases hpid : dpid = req.pid
  · -- Subcase A: hit active port's own c_; must be .inOnly → .both (.inBit → .hSing).
    rcases hmode with hm | hm
    · have hch : μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)) := by
        rcases hg_info with ⟨_, h⟩ | h
        · exact h hm
        · exact h .c_
      have hfr : ∀ z : QBFV Φ k, z ≠ bitV Φ k v b_i hb → z ≠ .inl (.mod (g .c_)) →
          z ≠ .inl (.mod (g .h)) → (blockingMove μ hne hneq).val z = μ.val z :=
        fun z h1 h2 h3 => blockingMove_apply_other' μ hτ hne hneq h1 h2 (by rw [hch]; exact h3)
      have hfr_mod : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) →
          (blockingMove μ hne hneq).val (.inl (.mod u)) = μ.val (.inl (.mod u)) :=
        fun u hu => hfr _ (by unfold bitV; intro h; cases h)
          (fun h => hu .c_ (by injection h with h; injection h))
          (fun h => hu .h (by injection h with h; injection h))
      have hfr_root : ∀ r : RootV, (blockingMove μ hne hneq).val (.inl (.root r)) = μ.val (.inl (.root r)) :=
        fun r => hfr _ (by unfold bitV; intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      have hfr_bit : ∀ (v' : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v')),
          (v' = v → idx.val ≠ b_i) →
          (blockingMove μ hne hneq).val (.inl (.bit ⟨v', idx⟩)) = μ.val (.inl (.bit ⟨v', idx⟩)) := by
        intro v' idx hne_idx
        refine hfr _ ?_ (by intro h; cases h) (by intro h; cases h)
        intro h; unfold bitV at h; injection h with h; injection h with h
        have hv' : v' = v := congrArg Sigma.fst h; subst hv'
        exact hne_idx rfl (congrArg (fun s => s.2.val) h)
      have hsp' : BitSplit Φ k v a_i b_i (blockingMove μ hne hneq) :=
        ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun idx hia hib => by rw [hfr_bit v idx (fun _ => hib)]; exact hsp.2.2.2 idx hia hib⟩
      have hg_req : findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some g := by
        rw [← hpid]; exact hg
      have htu_req : portTu Φ k req.pid.v req.pid.kind req.pid.slot = bitV Φ k v b_i hb := by
        rw [← hpid]; exact htu_eq
      -- PortActive / PortUnwind transition: .inBit → .hSing
      have hpa_step : ∀ c' a_in',
          PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (g pv))) none a_in' a (some req)
            (bitV Φ k v b_i hb) μ →
          PortActive Φ k req.pid.v req.pid.kind req.pid.slot c' (fun pv => .inl (.mod (g pv))) none a_in' a
            (some ⟨req.pid, .both⟩) (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        intro c' a_in' hpa
        rcases hpa with ⟨hent, h1 | ⟨hd, pk, hgeom, hsem, hbr, _⟩⟩
        · cases h1.2.1
        · have hpk : pk = .inBit := by
            cases pk <;> simp [PortCoreKind.bitReq] at hbr
            · rfl
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
          subst hpk
          have hgeom' : PortCoreGeom (portTv Φ k req.pid.v req.pid.kind req.pid.slot)
              (portTu Φ k req.pid.v req.pid.kind req.pid.slot) (fun pv => .inl (.mod (g pv))) .hSing
              (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
            rw [htu_req] at hgeom ⊢
            exact portCoreGeom_inBit_to_hSing hinj_g (fun _ h => by unfold bitV at h; cases h)
              (fun _ h => by unfold portTv at h; cases h) hgeom hτ hne hneq
          refine ⟨by rw [hfr _ (by unfold bitV; intro h; cases h)
              (fun h => by cases hinj_g h) (fun h => by cases hinj_g h), hent],
            Or.inr ⟨by rw [hfr _ (by unfold bitV; intro h; cases h)
              (fun h => by cases hinj_g h) (fun h => by cases hinj_g h), hd],
              .hSing, hgeom', hsem, rfl, fun h => by cases h⟩⟩
      have hpu_step : ∀ ret' a_in',
          PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (g pv))) none a_in' a (some req)
            (bitV Φ k v b_i hb) μ →
          a = a ∧ PortUnwind Φ k req.pid.v req.pid.kind req.pid.slot ret' (fun pv => .inl (.mod (g pv))) none a_in' a
            (some ⟨req.pid, .both⟩) (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        intro ret' a_in' hpu
        rcases hpu with ⟨hms, hout, h1 | h2 | ⟨hd, pk, hgeom, hbr, _⟩⟩
        · cases h1.2.1
        · cases h2.2.1
        · have hpk : pk = .inBit := by
            cases pk <;> simp [PortCoreKind.bitReq] at hbr
            · rfl
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
            · have := congrArg BitReq.mode hbr; rw [hm] at this; cases this
          subst hpk
          have hgeom' : PortCoreGeom (portTv Φ k req.pid.v req.pid.kind req.pid.slot)
              (portTu Φ k req.pid.v req.pid.kind req.pid.slot) (fun pv => .inl (.mod (g pv))) .hSing
              (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
            rw [htu_req] at hgeom ⊢
            exact portCoreGeom_inBit_to_hSing hinj_g (fun _ h => by unfold bitV at h; cases h)
              (fun _ h => by unfold portTv at h; cases h) hgeom hτ hne hneq
          exact ⟨rfl, hms, by rw [hfr _ (by unfold bitV; intro h; cases h)
              (fun h => by cases hinj_g h) (fun h => by cases hinj_g h), hout],
            Or.inr (Or.inr ⟨by rw [hfr _ (by unfold bitV; intro h; cases h)
              (fun h => by cases hinj_g h) (fun h => by cases hinj_g h), hd],
              .hSing, hgeom', rfl, fun h => by cases h⟩)⟩
      have hroot' : RootInv Φ k a (some ⟨req.pid, .both⟩) none (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
        · cases h1.2.1
        · cases h2.2.1
        · cases h3.2.1
        · cases h4.2.1
        · rcases h5 with ⟨hs, hm', hf', a0, hma⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_root, hs], by rw [hfr_root, hm'],
            by rw [hfr_root, hf'], a0,
            modActive_step_on_req (compileProg Φ) (modEmb_compileProg Φ k) hg_req (Or.inl rfl) hfr_mod hpa_step hpu_step hma⟩))))
        · rcases h6 with ⟨hm', hr, hf', a0, hmu⟩
          obtain ⟨_, hmu'⟩ := modUnwind_step_on_req (compileProg Φ) (modEmb_compileProg Φ k) hg_req hpu_step hmu
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hfr_root, hm'], by rw [hfr_root, hr],
            by rw [hfr_root, hf'], a0, hmu'⟩))))
      have hbit' : BitInv Φ k a (some ⟨req.pid, .both⟩) none (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
        refine ⟨(fun h => by cases h), fun v' => ?_⟩
        dsimp only
        by_cases hv : v = v'
        · subst hv; rw [if_pos rfl]
          have hord' : BitOpenOrder Φ ⟨req.pid, .both⟩ a_i b_i a := by
            unfold BitOpenOrder at hord ⊢; rw [hm] at hord; dsimp only at hord ⊢
            refine ⟨hord.1, by rw [← hpid]; exact htu_b, fun hr0 => ?_, fun hr1 => ?_⟩
            · have := hord.2; rw [hr0] at this; exact this.2
            · have := hord.2; rw [hr1] at this; exact this.2
          rw [hm] at hport_end; dsimp only at hport_end
          rcases hport_end with ⟨f, hf, hμf⟩
          have hfg : f = g := Option.some.inj (hf.symm.trans hg_req)
          rw [hfg] at hμf
          refine ⟨a_i, b_i, hb, hsp', hord', rfl, g, hg_req, ?_, ?_⟩
          · rw [hfr _ ?_ (by unfold portTv; intro h; cases h) (by unfold portTv; intro h; cases h), hμf]
            intro heq
            have htv_eq : portTvNat (numReads Φ v) req.pid.kind req.pid.slot = b_i := by
              unfold portTv bitV at heq; injection heq with heq; injection heq with heq
              have hval := congrArg (fun s => s.2.val) heq; dsimp only at hval
              unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
              rw [← hord.1, Nat.mod_eq_of_lt hsp.1] at hval; rw [← hord.1]; exact hval
            unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
            have := hsp.2.2.1; rw [hord.1, htv_eq] at this; exact this rfl
          · rw [htu_req]; exact blockingMove_apply_left μ hne hneq
        · rw [if_neg hv]
          have hcl := hbit.2 v'; dsimp only at hcl; rw [if_neg hv] at hcl
          intro idx; rw [hfr_bit v' idx (fun h => absurd h.symm hv)]; exact hcl idx
      exact ⟨a, some ⟨req.pid, .both⟩, none, .inl (.mod (g .h)), hpad', hroot', hbit'⟩
    · -- .cOnly with dpid = req.pid: a_i = portTuNat = b_i, contradicts a_i % 2 ≠ b_i % 2.
      exfalso
      unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
      have : a_i = b_i := by rw [hord.1, htu_b, hpid]
      exact hsp.2.2.1 (by rw [this])
  · -- Subcase B: dpid ≠ req.pid → divert into quiet port dpid.
    have hrest_g : PortRestState (fun pv => .inl (.mod (g pv))) μ := by
      rcases hg_info with ⟨heq, _⟩ | h
      · exact absurd heq.symm hpid
      · exact h
    have hch : μ.val (.inl (.mod (g .c_))) = .inl (.mod (g .h)) := hrest_g .c_
    have hfr : ∀ z : QBFV Φ k, z ≠ bitV Φ k v b_i hb → z ≠ .inl (.mod (g .c_)) →
        z ≠ .inl (.mod (g .h)) → (blockingMove μ hne hneq).val z = μ.val z :=
      fun z h1 h2 h3 => blockingMove_apply_other' μ hτ hne hneq h1 h2 (by rw [hch]; exact h3)
    have hfr_mod : ∀ u : ModV (compileProg Φ), (∀ pv, u ≠ g pv) →
        (blockingMove μ hne hneq).val (.inl (.mod u)) = μ.val (.inl (.mod u)) :=
      fun u hu => hfr _ (by unfold bitV; intro h; cases h)
        (fun h => hu .c_ (by injection h with h; injection h))
        (fun h => hu .h (by injection h with h; injection h))
    have hfr_root : ∀ r : RootV, (blockingMove μ hne hneq).val (.inl (.root r)) = μ.val (.inl (.root r)) :=
      fun r => hfr _ (by unfold bitV; intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    have hfr_bit : ∀ (v' : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v')),
        (v' = v → idx.val ≠ b_i) →
        (blockingMove μ hne hneq).val (.inl (.bit ⟨v', idx⟩)) = μ.val (.inl (.bit ⟨v', idx⟩)) := by
      intro v' idx hne_idx
      refine hfr _ ?_ (by intro h; cases h) (by intro h; cases h)
      intro h; unfold bitV at h; injection h with h; injection h with h
      have hv' : v' = v := congrArg Sigma.fst h; subst hv'
      exact hne_idx rfl (congrArg (fun s => s.2.val) h)
    have hsp' : BitSplit Φ k v a_i b_i (blockingMove μ hne hneq) :=
      ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun idx hia hib => by rw [hfr_bit v idx (fun _ => hib)]; exact hsp.2.2.2 idx hia hib⟩
    have hne_both : req.mode ≠ .both := by rcases hmode with h | h <;> rw [h] <;> intro hc <;> cases hc
    have hdiv_g : PortDiv (fun pv => .inl (.mod (g pv))) (portTu Φ k dpid.v dpid.kind dpid.slot)
        (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
      rw [htu_eq]
      exact portRest_enter_div hinj_g (fun _ h => by unfold bitV at h; cases h) hrest_g hτ hne hneq
    have hg_step : PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) none
        (bitV Φ k v b_i hb) μ →
        PortQuietDiv Φ k dpid.v dpid.kind dpid.slot (fun pv => .inl (.mod (g pv))) (some dpid)
        (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
      intro _; simp only [PortQuietDiv]; exact hdiv_g
    have hroot' : RootInv Φ k a (some req) (some dpid) (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
      rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
      · cases h1.2.1
      · cases h2.2.1
      · cases h3.2.1
      · cases h4.2.1
      · rcases h5 with ⟨hs, hm', hf', a0, hma⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_root, hs], by rw [hfr_root, hm'],
          by rw [hfr_root, hf'], a0,
          modActive_step_on_port (compileProg Φ) (modEmb_compileProg Φ k) hg (Or.inl rfl) (Or.inr rfl)
            hpid hne_both hfr_mod hg_step hma⟩))))
      · rcases h6 with ⟨_, _, _, a0, hmu⟩
        exact absurd (findPort_modUnwind_br_eq_pid (compileProg Φ) hmu hg) hpid
    have hbit' : BitInv Φ k a (some req) (some dpid) (.inl (.mod (g .h))) (blockingMove μ hne hneq) := by
      refine ⟨(fun h => by cases h), fun v' => ?_⟩
      dsimp only
      by_cases hv : v = v'
      · subst hv; rw [if_pos rfl]
        refine ⟨a_i, b_i, hb, hsp', hord, ?_⟩
        have hba_unch : ∀ (ha : a_i < bitLen Φ v),
            (blockingMove μ hne hneq).val (bitV Φ k v a_i ha) = μ.val (bitV Φ k v a_i ha) := by
          intro ha
          exact hfr_bit v ⟨a_i, ha⟩ (fun _ heq => hsp.2.2.1 (by dsimp only at heq; rw [heq]))
        rcases hmode with hm | hm <;> rw [hm] at hport_end ⊢ <;> dsimp only at hport_end ⊢
        · rcases hport_end with ⟨f, hf, hμf⟩
          have htv_eq : portTv Φ k v req.pid.kind req.pid.slot = bitV Φ k v a_i hsp.1 := by
            unfold portTv bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
            unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
            rw [← hord.1, Nat.mod_eq_of_lt hsp.1]
          exact ⟨⟨f, hf, by rw [htv_eq, hba_unch hsp.1, ← htv_eq, hμf]⟩,
            Or.inr ⟨dpid, rfl, hdv, hpid, htu_b, g, hg, blockingMove_apply_left μ hne hneq⟩⟩
        · rcases hport_end with ⟨f, hf, hμf⟩
          have htu_eq' : portTu Φ k v req.pid.kind req.pid.slot = bitV Φ k v a_i hsp.1 := by
            unfold portTu bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
            unfold BitOpenOrder at hord; rw [hm] at hord; dsimp only at hord
            rw [← hord.1, Nat.mod_eq_of_lt hsp.1]
          exact ⟨⟨f, hf, by rw [htu_eq', hba_unch hsp.1, ← htu_eq', hμf]⟩,
            Or.inr ⟨dpid, rfl, hdv, hpid, htu_b, g, hg, blockingMove_apply_left μ hne hneq⟩⟩
      · rw [if_neg hv]
        have hcl := hbit.2 v'; dsimp only at hcl; rw [if_neg hv] at hcl
        intro idx; rw [hfr_bit v' idx (fun h => absurd h.symm hv)]; exact hcl idx
    exact ⟨a, some req, some dpid, .inl (.mod (g .h)), hpad', hroot', hbit'⟩

theorem invAt_bit_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {req : BitReq Φ} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinv : InvAt Φ k a (some req) none τ μ)
    (hmode : req.mode = .inOnly ∨ req.mode = .cOnly)
    (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    {w : QBFV Φ k} (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    Inv Φ k (blockingMove μ hne hneq) := by
  rcases hinv with ⟨hpad, hroot, hbit⟩
  have hbi := hbit.2 req.pid.v; dsimp only at hbi; rw [if_pos rfl] at hbi
  rcases hbi with ⟨a_i, b_i, hb, hsp, hord, hbody⟩
  have ⟨hport_end, hτ_eq, hτ_self⟩ :
      (match req.mode with
       | .inOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
           μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp))
       | .cOnly => ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
           μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))
       | .both => False) ∧
      τ = bitV Φ k req.pid.v b_i hb ∧
      μ.val (bitV Φ k req.pid.v b_i hb) = bitV Φ k req.pid.v b_i hb := by
    rcases hmode with hm | hm <;> rw [hm] at hbody ⊢ <;> dsimp only at hbody ⊢
    · rcases hbody with ⟨hpe, ⟨_, hte, hts⟩ | ⟨_, hc, _⟩⟩
      · exact ⟨hpe, hte, hts⟩
      · cases hc
    · rcases hbody with ⟨hpe, ⟨_, hte, hts⟩ | ⟨_, hc, _⟩⟩
      · exact ⟨hpe, hte, hts⟩
      · cases hc
  subst hτ_eq
  have hpad' : PadsPaired Φ k (blockingMove μ hne hneq) :=
    padsPaired_blockingMove hk hpad hτ_self hne hneq h2
  have hw_ne : μ.val w ≠ w := (inv_unique_single Φ ⟨hpad, hroot, hbit⟩).2 w hne.symm
  rcases bit_step_classify hk hacc hpad hmode hsp hord hport_end hw_ne h1 h2 with
    ⟨hb2, hpa, rfl⟩ | ⟨hm, ha_lt, val, rfl, hcase⟩ | ⟨dpid, g, hdv, htu_b, hg, rfl⟩
  · exact invAt_bit_step_cascade hmode hroot hbit hsp hord hport_end hτ_self hb2 hpa hne hneq hpad'
  · rw [hm] at hport_end; dsimp only at hport_end
    rcases hport_end with ⟨f, hf, hμf⟩
    exact invAt_bit_step_close hm hroot hbit hsp hord hf hμf hτ_self hcase hne hneq hpad'
  · exact invAt_bit_step_hit_c hmode hroot hbit hsp hord hport_end hτ_self hdv htu_b hg hne hneq hpad'
theorem bitSplit_symm {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a_i b_i : ℕ} {μ : Matching (QBFV Φ k)}
    (hsp : BitSplit Φ k v a_i b_i μ) :
    BitSplit Φ k v b_i a_i μ := by
  have hL6 : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  rcases hsp with ⟨ha_lt, hb_lt, hpar, hmates⟩
  refine ⟨hb_lt, ha_lt, hpar.symm, fun idx hib hia => ?_⟩
  rw [hmates idx hia hib]
  congr 1; congr 1; congr 1; apply Fin.ext
  have hlt := idx.isLt
  have hdi_a := (cycDist_props hLeven ha_lt hlt)
  have hdb_a := (cycDist_props hLeven ha_lt hb_lt)
  have hdi_b := (cycDist_props hLeven hb_lt hlt)
  have hda_b := (cycDist_props hLeven hb_lt ha_lt)
  have hsum : (b_i + bitLen Φ v - a_i) % bitLen Φ v + (a_i + bitLen Φ v - b_i) % bitLen Φ v = bitLen Φ v := by
    rw [cycDist_eq ha_lt hb_lt, cycDist_eq hb_lt ha_lt]; split_ifs <;> omega
  have hrel : ((idx.val + bitLen Φ v - a_i) % bitLen Φ v < (b_i + bitLen Φ v - a_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - b_i) % bitLen Φ v =
        (idx.val + bitLen Φ v - a_i) % bitLen Φ v + (a_i + bitLen Φ v - b_i) % bitLen Φ v) ∨
      ((b_i + bitLen Φ v - a_i) % bitLen Φ v < (idx.val + bitLen Φ v - a_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - b_i) % bitLen Φ v =
        (idx.val + bitLen Φ v - a_i) % bitLen Φ v - (b_i + bitLen Φ v - a_i) % bitLen Φ v) := by
    rw [cycDist_eq ha_lt hlt, cycDist_eq ha_lt hb_lt, cycDist_eq hb_lt hlt, cycDist_eq hb_lt ha_lt]
    split_ifs <;> omega
  have hdb_odd : (b_i + bitLen Φ v - a_i) % bitLen Φ v % 2 = 1 := hdb_a.2.2.mpr hpar
  have hda_odd : (a_i + bitLen Φ v - b_i) % bitLen Φ v % 2 = 1 := hda_b.2.2.mpr hpar.symm
  unfold bitSplitMate; dsimp only
  have hiff : ((idx.val + bitLen Φ v - a_i) % bitLen Φ v < (b_i + bitLen Φ v - a_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - a_i) % bitLen Φ v % 2 = 1 ∨
      (b_i + bitLen Φ v - a_i) % bitLen Φ v < (idx.val + bitLen Φ v - a_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - a_i) % bitLen Φ v % 2 = 0) ↔
      ((idx.val + bitLen Φ v - b_i) % bitLen Φ v < (a_i + bitLen Φ v - b_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - b_i) % bitLen Φ v % 2 = 1 ∨
      (a_i + bitLen Φ v - b_i) % bitLen Φ v < (idx.val + bitLen Φ v - b_i) % bitLen Φ v ∧
      (idx.val + bitLen Φ v - b_i) % bitLen Φ v % 2 = 0) := by
    rcases hrel with ⟨hlt1, heq1⟩ | ⟨hlt2, heq2⟩ <;> omega
  simp only [hiff]

theorem bitClosed_open_at {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {val : Bool}
    {a_i : ℕ} {ha : a_i < bitLen Φ v} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hcl : BitClosed Φ k v val μ) (hτ : μ.val τ = τ)
    (hτ_nb : ∀ idx : Fin (bitLen Φ v), τ ≠ .inl (.bit ⟨v, idx⟩))
    (hne : τ ≠ bitV Φ k v a_i ha) (hneq : μ.val τ ≠ bitV Φ k v a_i ha) :
    let b_idx : Fin (bitLen Φ v) := if val then bitMatch1 Φ v ⟨a_i, ha⟩ else bitMatch0 Φ v ⟨a_i, ha⟩
    μ.val (bitV Φ k v a_i ha) = .inl (.bit ⟨v, b_idx⟩) ∧
    (blockingMove μ hne hneq).val (.inl (.bit ⟨v, b_idx⟩)) = .inl (.bit ⟨v, b_idx⟩) ∧
    BitSplit Φ k v a_i b_idx.val (blockingMove μ hne hneq) := by
  intro b_idx
  have hL6 : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  have hμa : μ.val (bitV Φ k v a_i ha) = .inl (.bit ⟨v, b_idx⟩) := hcl ⟨a_i, ha⟩
  have hb_ne_a : b_idx.val ≠ a_i := by
    cases val
    · simp only [b_idx, Bool.false_eq_true, ite_false, bitMatch0]; split_ifs <;> dsimp only <;> omega
    · simp only [b_idx, ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
  have hpar : a_i % 2 ≠ b_idx.val % 2 := by
    cases val
    · simp only [b_idx, Bool.false_eq_true, ite_false, bitMatch0]; split_ifs <;> dsimp only <;> omega
    · simp only [b_idx, ite_true, bitMatch1]; split_ifs <;> dsimp only <;> omega
  have hne_old : μ.val (bitV Φ k v a_i ha) ≠ bitV Φ k v a_i ha := by
    rw [hμa]; intro h; unfold bitV at h; injection h with h; injection h with h
    exact hb_ne_a (congrArg (fun s => s.2.val) h)
  refine ⟨hμa, by rw [← hμa]; exact blockingMove_apply_old μ hτ hne hneq hne_old,
    ha, b_idx.isLt, hpar, fun idx hia hib => ?_⟩
  have hne1 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ τ := (hτ_nb idx).symm
  have hne2 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ bitV Φ k v a_i ha :=
    fun h => hia (by unfold bitV at h; injection h with h; injection h with h; exact congrArg (fun s => s.2.val) h)
  have hne3 : (.inl (.bit ⟨v, idx⟩) : QBFV Φ k) ≠ μ.val (bitV Φ k v a_i ha) := by
    rw [hμa]; intro h; injection h with h; injection h with h
    exact hib (congrArg (fun s => s.2.val) h)
  rw [blockingMove_apply_other' μ hτ hne hneq hne1 hne2 hne3, hcl idx]
  congr 1; congr 1; congr 1; apply Fin.ext
  have hlt := idx.isLt
  have hdi_lt := (cycDist_props hLeven ha hlt).1
  have hdi_pos : 0 < (idx.val + bitLen Φ v - a_i) % bitLen Φ v := by
    have := (cycDist_props hLeven ha hlt).2.1.not.mpr hia; omega
  have hdi_par := (cycDist_props hLeven ha hlt).2.2
  have hdi_ne_db : (idx.val + bitLen Φ v - a_i) % bitLen Φ v ≠ (b_idx.val + bitLen Φ v - a_i) % bitLen Φ v := by
    rw [cycDist_eq ha hlt, cycDist_eq ha b_idx.isLt]; split_ifs <;> omega
  cases val
  · have hdb_cases : (a_i % 2 = 1 ∧ (b_idx.val + bitLen Φ v - a_i) % bitLen Φ v = 1) ∨
        (a_i % 2 = 0 ∧ (b_idx.val + bitLen Φ v - a_i) % bitLen Φ v = bitLen Φ v - 1) := by
      rw [cycDist_eq ha b_idx.isLt]
      simp only [b_idx, Bool.false_eq_true, ite_false, bitMatch0]
      split_ifs <;> dsimp only at *
      all_goals first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
    simp only [Bool.false_eq_true, ite_false, bitMatch0, bitSplitMate]
    rcases hdb_cases with ⟨ha1, hdb1⟩ | ⟨ha0, hdbL⟩
    · rw [hdb1]
      by_cases hp : idx.val % 2 = 1
      · rw [if_pos (Or.inr ⟨by omega, by have := hdi_par.not.mpr (by omega); omega⟩), cycNext_eq hlt]
        split_ifs <;> (try dsimp only) <;> omega
      · rw [if_neg (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd (hdi_par.mpr (by omega)) (by omega)]),
          cycPrev_eq hlt]
        split_ifs <;> (try dsimp only) <;> omega
    · rw [hdbL]
      by_cases hp : idx.val % 2 = 1
      · rw [if_pos (Or.inl ⟨by omega, hdi_par.mpr (by omega)⟩), cycNext_eq hlt]
        split_ifs <;> (try dsimp only) <;> omega
      · rw [if_neg (by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd (hdi_par.mp h) (by omega); omega]),
          cycPrev_eq hlt]
        split_ifs <;> (try dsimp only) <;> omega
  · have hdb_cases : (a_i % 2 = 0 ∧ (b_idx.val + bitLen Φ v - a_i) % bitLen Φ v = 1) ∨
        (a_i % 2 = 1 ∧ (b_idx.val + bitLen Φ v - a_i) % bitLen Φ v = bitLen Φ v - 1) := by
      rw [cycDist_eq ha b_idx.isLt]
      simp only [b_idx, ite_true, bitMatch1]
      split_ifs <;> dsimp only at *
      all_goals first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
    simp only [ite_true, bitMatch1, bitSplitMate]
    rcases hdb_cases with ⟨ha0, hdb1⟩ | ⟨ha1, hdbL⟩
    · rw [hdb1]
      by_cases hp : idx.val % 2 = 0
      · rw [if_pos (Or.inr ⟨by omega, by have := hdi_par.not.mpr (by omega); omega⟩), cycNext_eq hlt]
        (split_ifs <;> (try dsimp only)); omega
      · rw [if_neg (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd (hdi_par.mpr (by omega)) (by omega)]),
          cycPrev_eq hlt]
        (split_ifs <;> (try dsimp only)); omega
    · rw [hdbL]
      by_cases hp : idx.val % 2 = 0
      · rw [if_pos (Or.inl ⟨by omega, hdi_par.mpr (by omega)⟩), cycNext_eq hlt]
        (split_ifs <;> (try dsimp only)); omega
      · rw [if_neg (by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd (hdi_par.mp h) (by omega); omega]),
          cycPrev_eq hlt]
        (split_ifs <;> (try dsimp only)); omega
theorem bit_not_swants_port_c {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ} {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind slot = some f)
    (hne : μ.val (portTu Φ k v kind slot) ≠ portTu Φ k v kind slot) :
    ¬ SWants Φ hk μ (portTu Φ k v kind slot) (.inl (.mod (f .c_))) := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  cases kind with
  | f01 =>
    have hs0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) slot hf
    subst hs0
    have htu : portTu Φ k v .f01 0 = .inl (.bit ⟨v, ⟨1, by omega⟩⟩) := rfl
    rw [htu] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨1, by omega⟩⟩)
      (l1 := [bitV Φ k v 2 (by omega)] ++ padBlock Φ k 0 ++ [bitV Φ k v 0 (by omega)] ++ padBlock Φ k 1)
      (opt := []) (pads := padBlock Φ k 2) hne
      (by simp only [qbfPref, corePref]; unfold bitPref; simp [bitV, portVertList, hf, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 2 h)
  | f10 =>
    have hs0 := findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) slot hf
    subst hs0
    have htu : portTu Φ k v .f10 0 = .inl (.bit ⟨v, ⟨0, by omega⟩⟩) := rfl
    rw [htu] at hne ⊢
    exact not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨0, by omega⟩⟩)
      (l1 := portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
        [bitV Φ k v (bitLen Φ v - 1) (by omega)] ++ padBlock Φ k 1 ++ [bitV Φ k v 1 (by omega)])
      (opt := []) (pads := padBlock Φ k 2) hne
      (by simp only [qbfPref, corePref]; unfold bitPref; simp [bitV, portVertList, hf, List.append_assoc])
      (by simp) (fun _ h => mem_padBlock_inr 2 h)
  | r0 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v false slot hf
    have hlt : 4 * slot + 3 < bitLen Φ v := by simp [bitLen]; omega
    have htu : portTu Φ k v .r0 slot = .inl (.bit ⟨v, ⟨4 * slot + 3, hlt⟩⟩) := by
      unfold portTu; congr 1; congr 1; congr 1; apply Fin.ext; simp only [portTuNat]
      exact Nat.mod_eq_of_lt hlt
    rw [htu] at hne ⊢
    refine not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨4 * slot + 3, hlt⟩⟩)
      (l1 := [bitV Φ k v (4 * slot + 3 + 1) (by simp [bitLen] at hlt ⊢; omega)] ++ padBlock Φ k 0 ++
        [bitV Φ k v (4 * slot + 3 - 1) (by omega)])
      (opt := []) (pads := padBlock Φ k 1) hne ?_ (by simp) (fun _ h => mem_padBlock_inr 1 h)
    simp only [qbfPref, corePref]; unfold bitPref; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by simp [bitLen]; omega),
      dif_pos (by omega)]
    have hdiv : (4 * slot + 3 - 3) / 4 = slot := by omega
    have hmod : (4 * slot + 3 - 3) % 4 = 0 := by omega
    have hlt_r : (4 * slot + 3 - 3) / 4 < numReads Φ v := by rw [hdiv]; exact hs
    rw [dif_pos hlt_r]
    have hpol' : ((bitReads Φ v)[(4 * slot + 3 - 3) / 4]'hlt_r).pol = false := by
      simpa only [hdiv] using hpol
    rw [if_pos (Or.inl ⟨hpol', hmod⟩)]
    simp only [bitV, portVertList, hdiv, hpol, Bool.false_eq_true, ite_false, hf, List.append_assoc, List.cons_append, List.nil_append]
  | r1 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v true slot hf
    have hlt : 4 * slot + 4 < bitLen Φ v := by simp [bitLen]; omega
    have htu : portTu Φ k v .r1 slot = .inl (.bit ⟨v, ⟨4 * slot + 4, hlt⟩⟩) := by
      unfold portTu; congr 1; congr 1; congr 1; apply Fin.ext; simp only [portTuNat]
      exact Nat.mod_eq_of_lt hlt
    rw [htu] at hne ⊢
    refine not_swants_of_near_end hk hacc hpad (u := .bit ⟨v, ⟨4 * slot + 4, hlt⟩⟩)
      (l1 := [bitV Φ k v (4 * slot + 4 + 1) (by simp [bitLen] at hlt ⊢; omega)] ++ padBlock Φ k 0 ++
        [bitV Φ k v (4 * slot + 4 - 1) (by omega)])
      (opt := []) (pads := padBlock Φ k 1) hne ?_ (by simp) (fun _ h => mem_padBlock_inr 1 h)
    simp only [qbfPref, corePref]; unfold bitPref; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by simp [bitLen]; omega),
      dif_pos (by omega)]
    have hdiv : (4 * slot + 4 - 3) / 4 = slot := by omega
    have hmod : (4 * slot + 4 - 3) % 4 = 1 := by omega
    have hlt_r : (4 * slot + 4 - 3) / 4 < numReads Φ v := by rw [hdiv]; exact hs
    rw [dif_pos hlt_r]
    have hpol' : ((bitReads Φ v)[(4 * slot + 4 - 3) / 4]'hlt_r).pol = true := by
      simpa only [hdiv] using hpol
    rw [if_pos (Or.inr ⟨hpol', hmod⟩)]
    simp only [bitV, portVertList, hdiv, hpol, ite_true, hf, List.append_assoc, List.cons_append, List.nil_append]

theorem port_open_tv_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind slot = some f)
    {μ : Matching (QBFV Φ k)}
    (hcl : BitClosed Φ k v (a v) μ)
    (hτ : μ.val (.inl (.mod (f .inp))) = .inl (.mod (f .inp)))
    (hsw : SWants Φ hk μ (portTv Φ k v kind slot) (.inl (.mod (f .inp))))
    (hne : .inl (.mod (f .inp)) ≠ portTv Φ k v kind slot)
    (hneq : μ.val (.inl (.mod (f .inp))) ≠ portTv Φ k v kind slot) :
    (kind = .r0 → a v = false) ∧ (kind = .r1 → a v = true) ∧
    ∃ (b_i : ℕ) (hb : b_i < bitLen Φ v),
      BitSplit Φ k v (portTvNat (numReads Φ v) kind slot) b_i (blockingMove μ hne hneq) ∧
      BitOpenOrder Φ ⟨⟨v, kind, slot⟩, .inOnly⟩ (portTvNat (numReads Φ v) kind slot) b_i a ∧
      (blockingMove μ hne hneq).val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb ∧
      μ.val (portTv Φ k v kind slot) = bitV Φ k v b_i hb := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  -- Establish tv_nat < bitLen Φ v and tv = bitV ... tv_nat
  have htv_lt : portTvNat (numReads Φ v) kind slot < bitLen Φ v := by
    cases kind with
    | f01 => simp [portTvNat, bitLen]
    | f10 => simp [portTvNat, bitLen]
    | r0 => obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v false slot hf; simp [portTvNat, bitLen]; omega
    | r1 => obtain ⟨hs, _⟩ := findPort_compileProg_read_spec Φ v true slot hf; simp [portTvNat, bitLen]; omega
  have htv_eq : portTv Φ k v kind slot = bitV Φ k v (portTvNat (numReads Φ v) kind slot) htv_lt := by
    unfold portTv bitV; congr 1; congr 1; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt htv_lt
  -- Prove r0 → a v = false and r1 → a v = true using not_swants_of_first
  have hr0 : kind = .r0 → a v = false := by
    rintro rfl
    cases hav : a v
    · rfl
    · exfalso
      obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v false slot hf
      have hμ_tv : μ.val (bitV Φ k v (4 * slot + 4) (by simpa [portTvNat] using htv_lt)) =
          bitV Φ k v (4 * slot + 4 + 1) (by simp [bitLen]; omega) := by
        have h1 := hcl ⟨4 * slot + 4, by simpa [portTvNat] using htv_lt⟩
        rw [hav] at h1; simp only [ite_true, bitMatch1, show (4 * slot + 4) % 2 = 0 by omega, ite_true] at h1
        exact h1
      have hsw' : SWants Φ hk μ (bitV Φ k v (4 * slot + 4) (by simpa [portTvNat] using htv_lt)) (.inl (.mod (f .inp))) := by
        simpa [htv_eq, portTvNat] using hsw
      refine not_swants_of_first hk (tl := padBlock Φ k 0 ++
          portVertList Φ k v .r0 slot .inp ++ padBlock Φ k 1 ++
          [bitV Φ k v (4 * slot + 4 - 1) (by simp [bitLen]; omega)] ++ padBlock Φ k 2) ?_ hsw'
      rw [hμ_tv]; simp only [qbfPref, corePref, bitV]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by simp [bitLen]; omega), dif_pos (by omega)]
      have hdiv : (4 * slot + 4 - 3) / 4 = slot := by omega
      have hmod : (4 * slot + 4 - 3) % 4 = 1 := by omega
      have hlt_r : (4 * slot + 4 - 3) / 4 < numReads Φ v := by rw [hdiv]; exact hs
      rw [dif_pos hlt_r]
      have hpol' : ((bitReads Φ v)[(4 * slot + 4 - 3) / 4]'hlt_r).pol = false := by simpa only [hdiv] using hpol
      rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [omega; (rw [hpol'] at h; cases h)]), if_pos (Or.inl ⟨hpol', hmod⟩)]
      simp only [hdiv, hpol, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append, List.nil_append]
  have hr1 : kind = .r1 → a v = true := by
    rintro rfl
    cases hav : a v
    · exfalso
      obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v true slot hf
      have hμ_tv : μ.val (bitV Φ k v (4 * slot + 5) (by simpa [portTvNat] using htv_lt)) =
          bitV Φ k v (4 * slot + 5 + 1) (by simp [bitLen]; omega) := by
        have h1 := hcl ⟨4 * slot + 5, by simpa [portTvNat] using htv_lt⟩
        rw [hav] at h1
        simp only [Bool.false_eq_true, ite_false, bitMatch0, show 4 * slot + 5 ≠ 0 by omega,
          show 4 * slot + 5 ≠ bitLen Φ v - 1 by simp [bitLen]; omega,
          show (4 * slot + 5) % 2 = 1 by omega, ite_false] at h1
        exact h1
      have hsw' : SWants Φ hk μ (bitV Φ k v (4 * slot + 5) (by simpa [portTvNat] using htv_lt)) (.inl (.mod (f .inp))) := by
        simpa [htv_eq, portTvNat] using hsw
      refine not_swants_of_first hk (tl := padBlock Φ k 0 ++
          portVertList Φ k v .r1 slot .inp ++ padBlock Φ k 1 ++
          [bitV Φ k v (4 * slot + 5 - 1) (by simp [bitLen]; omega)] ++ padBlock Φ k 2) ?_ hsw'
      rw [hμ_tv]; simp only [qbfPref, corePref, bitV]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by simp [bitLen]; omega), dif_pos (by omega)]
      have hdiv : (4 * slot + 5 - 3) / 4 = slot := by omega
      have hmod : (4 * slot + 5 - 3) % 4 = 2 := by omega
      have hlt_r : (4 * slot + 5 - 3) / 4 < numReads Φ v := by rw [hdiv]; exact hs
      rw [dif_pos hlt_r]
      have hpol' : ((bitReads Φ v)[(4 * slot + 5 - 3) / 4]'hlt_r).pol = true := by simpa only [hdiv] using hpol
      rw [if_neg (by simp), if_pos (Or.inr ⟨hpol', hmod⟩)]
      simp only [hdiv, hpol, ite_true, List.append_assoc, List.cons_append, List.nil_append]
    · rfl
  -- Now apply bitClosed_open_at.
  have hne' : .inl (.mod (f .inp)) ≠ bitV Φ k v (portTvNat (numReads Φ v) kind slot) htv_lt := by
    rw [← htv_eq]; exact hne
  have hneq' : μ.val (.inl (.mod (f .inp))) ≠ bitV Φ k v (portTvNat (numReads Φ v) kind slot) htv_lt := by
    rw [← htv_eq]; exact hneq
  obtain ⟨hμ_tv, hτ_b, hsp'⟩ := bitClosed_open_at hcl hτ (fun _ h => by cases h) hne' hneq'
  set b_idx : Fin (bitLen Φ v) :=
    if a v then bitMatch1 Φ v ⟨portTvNat (numReads Φ v) kind slot, htv_lt⟩
    else bitMatch0 Φ v ⟨portTvNat (numReads Φ v) kind slot, htv_lt⟩
  have hbm_eq : blockingMove μ hne hneq = blockingMove μ hne' hneq' := by
    apply Subtype.ext; apply Equiv.ext; intro z; simp only [blockingMove, htv_eq]
  refine ⟨hr0, hr1, b_idx.val, b_idx.isLt, by rw [hbm_eq]; exact hsp', ?_,
    by rw [hbm_eq]; exact hτ_b, by rw [htv_eq]; exact hμ_tv⟩
  -- BitOpenOrder Φ ⟨⟨v, kind, slot⟩, .inOnly⟩ (portTvNat ...) b_idx.val a
  unfold BitOpenOrder; dsimp only
  cases kind with
  | r0 =>
    have hav := hr0 rfl
    refine ⟨rfl, ?_, hav⟩
    simp only [b_idx, hav, Bool.false_eq_true, ite_false, bitMatch0, portTvNat]
    split_ifs <;> dsimp only <;> simp only [bitLen] at * <;> omega
  | r1 =>
    have hav := hr1 rfl
    refine ⟨rfl, ?_, hav⟩
    simp only [b_idx, hav, ite_true, bitMatch1, portTvNat]
    split_ifs <;> dsimp only <;> omega
  | f01 =>
    refine ⟨rfl, rfl, ?_⟩
    cases hav : a v <;> simp only [b_idx, hav, Bool.false_eq_true, ite_false, ite_true, bitMatch0, bitMatch1, portTvNat] <;>
      split_ifs <;> dsimp only <;> omega
  | f10 =>
    refine ⟨rfl, by simp [portTvNat, bitLen], ?_⟩
    cases hav : a v <;> simp only [b_idx, hav, Bool.false_eq_true, ite_false, ite_true, bitMatch0, bitMatch1, portTvNat] <;>
      split_ifs <;> dsimp only <;> (try simp [bitLen] at *) <;> omega
theorem bitInv_congr_both {Φ : QBF} {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {pid : PortId Φ} {τ τ' : QBFV Φ k} {μ μ' : Matching (QBFV Φ k)}
    (h : ∀ b : BitV Φ, μ'.val (.inl (.bit b)) = μ.val (.inl (.bit b)))
    (hbit : BitInv Φ k a (some ⟨pid, .both⟩) none τ μ) :
    BitInv Φ k a (some ⟨pid, .both⟩) none τ' μ' := by
  refine ⟨hbit.1, fun v' => ?_⟩
  have hv := hbit.2 v'; dsimp only at hv ⊢
  split_ifs with heq
  · rw [if_pos heq] at hv
    rcases hv with ⟨a_i, b_i, hb, ⟨ha, hb', hp, hm⟩, hord, hd, f, hf, htv, htu⟩
    exact ⟨a_i, b_i, hb, ⟨ha, hb', hp, fun idx h1 h2 => by rw [h]; exact hm idx h1 h2⟩,
      hord, hd, f, hf, by rw [← htv]; exact h _, by rw [← htu]; exact h _⟩
  · rw [if_neg heq] at hv; intro idx; rw [h]; exact hv idx
/-- Part 1 of `PortCoreGeom` step: `.sSing`, `.inSing`, `.tinCyc`, `.hSing`. -/
theorem portCore_step_part1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (compileProg Φ)} (hf : findPort (compileProg Φ) v kind slot = some f)
    {caller ret : QBFV Φ k}
    (hpref : ∀ pv, qbfPref Φ k (.inl (.mod (f pv))) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pv)
    {a_in a : Fin Φ.qprefix.length → Bool} {pk : PortCoreKind}
    (hpk_sub : pk = .sSing ∨ pk = .inSing ∨ pk = .tinCyc ∨ pk = .hSing)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (_hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hgeom : PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pk τ μ)
    (hd_mode : (μ.val (.inl (.mod (f .ent))) = caller ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .out))) ∨
               (μ.val (.inl (.mod (f .out))) = ret ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .ent))))
    (hbit : BitInv Φ k a (pk.bitReq ⟨v, kind, slot⟩) none τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    (∃ (pk' : PortCoreKind) (τ' : QBFV Φ k),
      PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pk' τ' μ' ∧
      (PortCoreSem v kind pk a_in a → PortCoreSem v kind pk' a_in a) ∧
      BitInv Φ k a (pk'.bitReq ⟨v, kind, slot⟩) none τ' μ' ∧
      (∀ pv : PortV, pv = .ent ∨ pv = .d ∨ pv = .out → μ'.val (.inl (.mod (f pv))) = μ.val (.inl (.mod (f pv)))) ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (pk = .sSing ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .ent)) ∧
      μ'.val (.inl (.mod (f .d))) = .inl (.mod (f .d)) ∧
      μ'.val (.inl (.mod (f .ent))) = .inl (.mod (f .s)) ∧
      μ'.val (.inl (.mod (f .x))) = .inl (.mod (f .inp)) ∧
      μ'.val (.inl (.mod (f .h))) = .inl (.mod (f .c_)) ∧
      μ'.val (.inl (.mod (f .e))) = .inl (.mod (f .q)) ∧
      μ'.val (.inl (.mod (f .out))) = μ.val (.inl (.mod (f .out))) ∧
      SinkRest (fun t => .inl (.mod (f (.tin t)))) μ' ∧
      SinkRest (fun t => .inl (.mod (f (.tq t)))) μ' ∧
      BitInv Φ k a none none (.inl (.mod (f .d))) μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) := by
  intro μ'
  set L : PortV → QBFV Φ k := fun p => .inl (.mod (f p))
  have hinj : Function.Injective L := fun p1 p2 h =>
    findPort_injective (compileProg Φ) v kind slot hf (by injection h with h; injection h)
  have hfr_local : ∀ {p1 p2 p3 : PortV},
      τ = L p1 → w = L p2 → μ.val (L p2) = L p3 → μ.val (L p1) = L p1 →
      (∀ z : QBFV Φ k, (∀ pv, z ≠ L pv) → μ'.val z = μ.val z) ∧
      (∀ pv : PortV, pv ≠ p1 → pv ≠ p2 → pv ≠ p3 → μ'.val (L pv) = μ.val (L pv)) := by
    intro p1 p2 p3 hτ1 hw2 hμ2 hself
    refine ⟨fun z hz => blockingMove_apply_other' μ (by rw [hτ1]; exact hself) hne hneq
        (by rw [hτ1]; exact hz p1) (by rw [hw2]; exact hz p2) (by rw [hw2, hμ2]; exact hz p3),
      fun pv h1' h2' h3' => blockingMove_apply_other' μ (by rw [hτ1]; exact hself) hne hneq
        (by rw [hτ1]; exact fun h => h1' (hinj h)) (by rw [hw2]; exact fun h => h2' (hinj h))
        (by rw [hw2, hμ2]; exact fun h => h3' (hinj h))⟩
  rcases hpk_sub with rfl | rfl | rfl | rfl
  · -- .sSing: τ = L .s
    rcases hgeom with ⟨rfl, hs, hx, hh, he, htin, htq⟩
    have hmem := h1.1; rw [hpref .s] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | (rfl | rfl)) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .s, L (.tq .d)] ++ padBlock Φ k 1)
        (by rw [hpref .q, match_symm he]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock0m1 hk hpad hp0 h2
    · -- w = L .ent
      rcases hd_mode with ⟨hent_c, _⟩ | ⟨_, hde⟩
      · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .s] ++ padBlock Φ k 1 ++ [L .d] ++ padBlock Φ k 2)
          (by rw [hpref .ent, hent_c]; simp [portPref, List.append_assoc]) h2
      · -- PortUnwind exit to .d.
        obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl (match_symm hde) hs
        have hne_ed : μ.val (L .ent) ≠ L .ent := by rw [match_symm hde]; exact fun h => by cases hinj h
        refine Or.inr ⟨rfl, hde, by rw [← match_symm hde]; exact blockingMove_apply_old μ hs hne hneq hne_ed,
          blockingMove_apply_right μ hne hneq,
          by rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hx],
          by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hh],
          by rw [hfr_in .e (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), he],
          hfr_in .out (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
          ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
           by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
          ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
           by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
          fun r => hfr_out _ (fun _ h => by cases h)⟩
    · -- w = L .x → .inSing.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl hx hs
      have hne_xi : μ.val (L .x) ≠ L .x := by rw [hx]; exact fun h => by cases hinj h
      refine Or.inl ⟨.inSing, L .inp,
        ⟨rfl, by rw [← hx]; exact blockingMove_apply_old μ hs hne hneq hne_xi,
         blockingMove_apply_left μ hne hneq,
         by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hh],
         by rw [hfr_in .e (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), he],
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- .inSing: τ = L .inp
    rcases hgeom with ⟨rfl, hinp, hsx, hh, he, htin, htq⟩
    have hmem := h1.1; rw [hpref .inp] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | (rfl | rfl)) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .inp] ++ padBlock Φ k 1)
        (by rw [hpref .x, match_symm hsx]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = tv → open bit (.inSing → .inBit).
      have hcl_v : BitClosed Φ k v (a v) μ := hbit.2 v
      obtain ⟨hr0, hr1, b_i, hb, hsp', hord', hτ_b, hμ_tv⟩ :=
        port_open_tv_step hk hf hcl_v hinp h2 hne hneq
      have hfr_nonbit : ∀ z : QBFV Φ k, z ≠ L .inp → (∀ idx : Fin (bitLen Φ v), z ≠ .inl (.bit ⟨v, idx⟩)) →
          μ'.val z = μ.val z :=
        fun z h1' h2' => blockingMove_apply_other' μ hinp hne hneq h1' (h2' _) (by rw [hμ_tv]; exact h2' _)
      have hfr_pv : ∀ pv : PortV, pv ≠ .inp → μ'.val (L pv) = μ.val (L pv) :=
        fun pv hpv => hfr_nonbit (L pv) (fun h => hpv (hinj h)) (fun _ h => by cases h)
      refine Or.inl ⟨.inBit, bitV Φ k v b_i hb,
        ⟨by rw [hfr_pv .s (by intro h; cases h), hsx], blockingMove_apply_left μ hne hneq,
         by rw [hfr_pv .h (by intro h; cases h), hh], by rw [hfr_pv .e (by intro h; cases h), he],
         ⟨by rw [hfr_pv (.tin .d) (by intro h; cases h), htin.1], by rw [hfr_pv (.tin .b) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_pv (.tq .d) (by intro h; cases h), htq.1], by rw [hfr_pv (.tq .b) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => by
          simp only [PortCoreSem] at hsem ⊢
          cases kind
          · exact ⟨by rw [← hsem]; exact hr0 rfl, hsem⟩
          · exact ⟨by rw [← hsem]; exact hr1 rfl, hsem⟩
          · exact hsem
          · exact hsem,
        ⟨(fun h => by cases h), fun v' => by
          simp only [PortCoreKind.bitReq]
          by_cases hv : v = v'
          · subst hv; rw [if_pos rfl]
            exact ⟨portTvNat (numReads Φ v) kind slot, b_i, hb, hsp', hord',
              ⟨f, hf, blockingMove_apply_right μ hne hneq⟩, Or.inl ⟨trivial, rfl, hτ_b⟩⟩
          · rw [if_neg hv]; intro idx
            rw [hfr_nonbit _ (by intro h; cases h) (fun _ h => hv (by injection h with h; injection h with h; exact (congrArg Sigma.fst h).symm))]
            exact hbit.2 v' idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_pv _ (by intro h; cases h),
        fun u hu => hfr_nonbit _ (fun h => hu .inp (by injection h with h; injection h)) (fun _ h => by cases h),
        fun r => hfr_nonbit _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · -- w = L (.tin .d) → .tinCyc.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl htin.1 hinp
      have hne_da : μ.val (L (.tin .d)) ≠ L (.tin .d) := by rw [htin.1]; exact fun h => by cases hinj h
      refine Or.inl ⟨.tinCyc, L (.tin .a),
        ⟨⟨blockingMove_apply_right μ hne hneq,
          Or.inl ⟨rfl, by rw [← htin.1]; exact blockingMove_apply_old μ hinp hne hneq hne_da,
            by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩⟩,
         by rw [hfr_in .s (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hsx],
         by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hh],
         by rw [hfr_in .e (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), he],
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- .tinCyc: use sinkCyc_step.
    rcases hgeom with ⟨hsc, hsx, hh, he, htq⟩
    have hτ_self : μ.val τ = τ := (sinkCyc_single (fun s1 s2 h => by have := hinj h; cases this; rfl)
      (fun t h => by have := hinj h; cases this) hsc).1
    obtain ⟨τ', hsc', hfr_s⟩ := sinkCyc_step hk
      (fun s1 s2 h => by have := hinj h; cases this; rfl)
      (fun s => by rw [hpref (.tin s)]; rfl) hpad hsc hτ_self hne hneq h1 h2
    have hfr_ns : ∀ pv : PortV, (∀ t, pv ≠ .tin t) → μ'.val (L pv) = μ.val (L pv) :=
      fun pv hpv => hfr_s (L pv) (fun t h => hpv t (hinj h))
    refine Or.inl ⟨.tinCyc, τ',
      ⟨hsc', by rw [hfr_ns .s (fun _ h => by cases h), hsx],
       by rw [hfr_ns .h (fun _ h => by cases h), hh],
       by rw [hfr_ns .e (fun _ h => by cases h), he],
       ⟨by rw [hfr_ns (.tq .d) (fun _ h => by cases h), htq.1],
        by rw [hfr_ns (.tq .b) (fun _ h => by cases h), htq.2]⟩⟩,
      fun hsem => hsem,
      ⟨fun _ => rfl, fun v' idx => by rw [hfr_s _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
      fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_ns _ (fun _ h => by cases h),
      fun u hu => hfr_s _ (fun t h => hu (.tin t) (by injection h with h; injection h)),
      fun r => hfr_s _ (fun _ h => by cases h)⟩
  · -- .hSing: τ = L .h, br = some ⟨pid, .both⟩
    rcases hgeom with ⟨rfl, hh, hsx, hinv, hctu, heq, htin, htq⟩
    have hmem := h1.1; rw [hpref .h] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .h] ++ padBlock Φ k 1)
        (by rw [hpref .c_, hctu]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = L .e → .qSing.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl heq hh
      have hne_eq : μ.val (L .e) ≠ L .e := by rw [heq]; exact fun h => by cases hinj h
      refine Or.inl ⟨.qSing, L .q,
        ⟨rfl, by rw [← heq]; exact blockingMove_apply_old μ hh hne hneq hne_eq,
         by rw [hfr_in .s (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hsx],
         by rw [hfr_in .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hinv],
         by rw [hfr_in .c_ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hctu],
         blockingMove_apply_left μ hne hneq,
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        bitInv_congr_both (fun b => hfr_out _ (fun _ h => by cases h)) hbit,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
/-- Second half of `PortCoreGeom` step: `.qSing`, `.tqCyc`, `.xSing`, `.cSing`, `.eSing`. -/
theorem portCore_step_part2 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (compileProg Φ)} (hf : findPort (compileProg Φ) v kind slot = some f)
    {caller ret : QBFV Φ k}
    (hpref : ∀ pv, qbfPref Φ k (.inl (.mod (f pv))) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pv)
    {a_in a : Fin Φ.qprefix.length → Bool} {pk : PortCoreKind}
    (hpk_sub : pk = .qSing ∨ pk = .tqCyc ∨ pk = .xSing ∨ pk = .cSing ∨ pk = .eSing)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hgeom : PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pk τ μ)
    (hd_mode : (μ.val (.inl (.mod (f .ent))) = caller ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .out))) ∨
               (μ.val (.inl (.mod (f .out))) = ret ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .ent))))
    (hbit : BitInv Φ k a (pk.bitReq ⟨v, kind, slot⟩) none τ μ)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    (∃ (pk' : PortCoreKind) (τ' : QBFV Φ k),
      PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pk' τ' μ' ∧
      (PortCoreSem v kind pk a_in a → PortCoreSem v kind pk' a_in a) ∧
      BitInv Φ k a (pk'.bitReq ⟨v, kind, slot⟩) none τ' μ' ∧
      (∀ pv : PortV, pv = .ent ∨ pv = .d ∨ pv = .out → μ'.val (.inl (.mod (f pv))) = μ.val (.inl (.mod (f pv)))) ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (pk = .eSing ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .out)) ∧
      μ'.val (.inl (.mod (f .out))) = .inl (.mod (f .out)) ∧
      μ'.val (.inl (.mod (f .d))) = .inl (.mod (f .e)) ∧
      μ'.val (.inl (.mod (f .q))) = .inl (.mod (f .s)) ∧
      μ'.val (.inl (.mod (f .x))) = .inl (.mod (f .inp)) ∧
      μ'.val (.inl (.mod (f .h))) = .inl (.mod (f .c_)) ∧
      μ'.val (.inl (.mod (f .ent))) = μ.val (.inl (.mod (f .ent))) ∧
      SinkRest (fun t => .inl (.mod (f (.tin t)))) μ' ∧
      SinkRest (fun t => .inl (.mod (f (.tq t)))) μ' ∧
      BitInv Φ k a none none (.inl (.mod (f .out))) μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) := by
  intro μ'
  set L : PortV → QBFV Φ k := fun p => .inl (.mod (f p))
  have hinj : Function.Injective L := fun p1 p2 h =>
    findPort_injective (compileProg Φ) v kind slot hf (by injection h with h; injection h)
  have hfr_local : ∀ {p1 p2 p3 : PortV},
      τ = L p1 → w = L p2 → μ.val (L p2) = L p3 → μ.val (L p1) = L p1 →
      (∀ z : QBFV Φ k, (∀ pv, z ≠ L pv) → μ'.val z = μ.val z) ∧
      (∀ pv : PortV, pv ≠ p1 → pv ≠ p2 → pv ≠ p3 → μ'.val (L pv) = μ.val (L pv)) := by
    intro p1 p2 p3 hτ1 hw2 hμ2 hself
    refine ⟨fun z hz => blockingMove_apply_other' μ (by rw [hτ1]; exact hself) hne hneq
        (by rw [hτ1]; exact hz p1) (by rw [hw2]; exact hz p2) (by rw [hw2, hμ2]; exact hz p3),
      fun pv h1' h2' h3' => blockingMove_apply_other' μ (by rw [hτ1]; exact hself) hne hneq
        (by rw [hτ1]; exact fun h => h1' (hinj h)) (by rw [hw2]; exact fun h => h2' (hinj h))
        (by rw [hw2, hμ2]; exact fun h => h3' (hinj h))⟩
  rcases hpk_sub with rfl | rfl | rfl | rfl | rfl
  · -- .qSing: τ = L .q, br = some ⟨pid, .both⟩
    rcases hgeom with ⟨rfl, hq, hsx, hinv, hctu, hhe, htin, htq⟩
    have hmem := h1.1; rw [hpref .q] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | (rfl | rfl)) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .q, L .d] ++ padBlock Φ k 1)
        (by rw [hpref .e, match_symm hhe]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = L .s → .xSing.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl hsx hq
      have hne_sx : μ.val (L .s) ≠ L .s := by rw [hsx]; exact fun h => by cases hinj h
      refine Or.inl ⟨.xSing, L .x,
        ⟨rfl, by rw [← hsx]; exact blockingMove_apply_old μ hq hne hneq hne_sx,
         blockingMove_apply_left μ hne hneq,
         by rw [hfr_in .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hinv],
         by rw [hfr_in .c_ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hctu],
         by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hhe],
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        bitInv_congr_both (fun b => hfr_out _ (fun _ h => by cases h)) hbit,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · -- w = L (.tq .d) → .tqCyc.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl htq.1 hq
      have hne_da : μ.val (L (.tq .d)) ≠ L (.tq .d) := by rw [htq.1]; exact fun h => by cases hinj h
      refine Or.inl ⟨.tqCyc, L (.tq .a),
        ⟨⟨blockingMove_apply_right μ hne hneq,
          Or.inl ⟨rfl, by rw [← htq.1]; exact blockingMove_apply_old μ hq hne hneq hne_da,
            by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
         by rw [hfr_in .s (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hsx],
         by rw [hfr_in .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hinv],
         by rw [hfr_in .c_ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hctu],
         by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hhe],
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩⟩,
        fun hsem => hsem,
        bitInv_congr_both (fun b => hfr_out _ (fun _ h => by cases h)) hbit,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- .tqCyc: use sinkCyc_step.
    rcases hgeom with ⟨hsc, hsx, hinv, hctu, hhe, htin⟩
    have hτ_self : μ.val τ = τ := (sinkCyc_single (fun s1 s2 h => by have := hinj h; cases this; rfl)
      (fun t h => by have := hinj h; cases this) hsc).1
    obtain ⟨τ', hsc', hfr_s⟩ := sinkCyc_step hk
      (fun s1 s2 h => by have := hinj h; cases this; rfl)
      (fun s => by rw [hpref (.tq s)]; rfl) hpad hsc hτ_self hne hneq h1 h2
    have hfr_ns : ∀ pv : PortV, (∀ t, pv ≠ .tq t) → μ'.val (L pv) = μ.val (L pv) :=
      fun pv hpv => hfr_s (L pv) (fun t h => hpv t (hinj h))
    refine Or.inl ⟨.tqCyc, τ',
      ⟨hsc', by rw [hfr_ns .s (fun _ h => by cases h), hsx],
       by rw [hfr_ns .inp (fun _ h => by cases h), hinv],
       by rw [hfr_ns .c_ (fun _ h => by cases h), hctu],
       by rw [hfr_ns .h (fun _ h => by cases h), hhe],
       ⟨by rw [hfr_ns (.tin .d) (fun _ h => by cases h), htin.1],
        by rw [hfr_ns (.tin .b) (fun _ h => by cases h), htin.2]⟩⟩,
      fun hsem => hsem,
      bitInv_congr_both (fun b => hfr_s _ (fun _ h => by cases h)) hbit,
      fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_ns _ (fun _ h => by cases h),
      fun u hu => hfr_s _ (fun t h => hu (.tq t) (by injection h with h; injection h)),
      fun r => hfr_s _ (fun _ h => by cases h)⟩
  · -- .xSing: τ = L .x, br = some ⟨pid, .both⟩ → .cBit (.both → .cOnly, frees tv).
    rcases hgeom with ⟨rfl, hx, hqs, hinv, hctu, hhe, htin, htq⟩
    have hmem := h1.1; rw [hpref .x] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock0m1 Φ k ++ [L .ent, L .x] ++ padBlock Φ k 1)
        (by rw [hpref .s, match_symm hqs]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = L .inp (matched to tv) → .cBit, τ' = tv.
      have hfr_z : ∀ z : QBFV Φ k, z ≠ L .x → z ≠ L .inp → z ≠ portTv Φ k v kind slot → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hx hne hneq h1' h2' (by rw [hinv]; exact h3')
      have hfr_pv : ∀ pv : PortV, pv ≠ .x → pv ≠ .inp → μ'.val (L pv) = μ.val (L pv) :=
        fun pv h1' h2' => hfr_z (L pv) (fun h => h1' (hinj h)) (fun h => h2' (hinj h))
          (by unfold portTv; intro h; cases h)
      have hbi := hbit.2 v; simp only [PortCoreKind.bitReq] at hbi; rw [if_pos trivial] at hbi
      rcases hbi with ⟨a_i, b_i, hb, hsp, hord, _, f', hf', htv_f', htu_f'⟩
      have hff' : f' = f := Option.some.inj (hf'.symm.trans hf); rw [hff'] at htu_f'
      have htv_eq : portTv Φ k v kind slot = bitV Φ k v a_i hsp.1 := by
        unfold portTv bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
        unfold BitOpenOrder at hord; dsimp only at hord
        rw [← hord.1, Nat.mod_eq_of_lt hsp.1]
      have hne_tv : μ.val (L .inp) ≠ L .inp := by rw [hinv]; unfold portTv; intro h; cases h
      have hτ_tv : μ'.val (bitV Φ k v a_i hsp.1) = bitV Φ k v a_i hsp.1 := by
        rw [← htv_eq, ← hinv]; exact blockingMove_apply_old μ hx hne hneq hne_tv
      have hsp' : BitSplit Φ k v b_i a_i μ' := by
        have hsym := bitSplit_symm hsp
        refine ⟨hsym.1, hsym.2.1, hsym.2.2.1, fun idx hib hia => ?_⟩
        rw [hfr_z _ (by intro h; cases h) (by intro h; cases h)
          (by rw [htv_eq]; intro h; unfold bitV at h; injection h with h; injection h with h; exact hia (congrArg (fun s => s.2.val) h))]
        exact hsym.2.2.2 idx hib hia
      have hord' : BitOpenOrder Φ ⟨⟨v, kind, slot⟩, .cOnly⟩ b_i a_i a := by
        unfold BitOpenOrder at hord ⊢; dsimp only at hord ⊢
        rcases hord with ⟨ha_eq, hb_eq, hr0, hr1⟩
        refine ⟨hb_eq, ?_⟩
        cases kind
        · exact ⟨ha_eq, hr0 rfl⟩
        · exact ⟨ha_eq, hr1 rfl⟩
        · exact ⟨by rw [hb_eq]; rfl, by rw [ha_eq]; rfl⟩
        · refine ⟨by rw [hb_eq]; rfl, ?_⟩
          rw [ha_eq]; simp [portTvNat]; omega
      refine Or.inl ⟨.cBit, bitV Φ k v a_i hsp.1,
        ⟨by rw [hfr_pv .q (by intro h; cases h) (by intro h; cases h), hqs],
         blockingMove_apply_left μ hne hneq,
         by rw [hfr_pv .c_ (by intro h; cases h) (by intro h; cases h), hctu],
         by rw [hfr_pv .h (by intro h; cases h) (by intro h; cases h), hhe],
         ⟨by rw [hfr_pv (.tin .d) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_pv (.tin .b) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_pv (.tq .d) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_pv (.tq .b) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        ⟨(fun h => by cases h), fun v' => by
          simp only [PortCoreKind.bitReq]
          by_cases hv : v = v'
          · subst hv; rw [if_pos rfl]
            refine ⟨b_i, a_i, hsp.1, hsp', hord', ⟨f, hf, ?_⟩, Or.inl ⟨trivial, rfl, hτ_tv⟩⟩
            rw [hfr_z _ (by unfold portTu; intro h; cases h) (by unfold portTu; intro h; cases h) ?_, htu_f']
            intro heq
            have h1' : portTu Φ k v kind slot = bitV Φ k v b_i hb := by
              unfold portTu bitV; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
              unfold BitOpenOrder at hord; dsimp only at hord
              rw [← hord.2.1, Nat.mod_eq_of_lt hb]
            rw [h1', htv_eq] at heq; unfold bitV at heq; injection heq with heq; injection heq with heq
            have hba := congrArg (fun s => s.2.val) heq; dsimp only at hba
            exact hsp.2.2.1 (by rw [hba])
          · rw [if_neg hv]
            have hcl := hbit.2 v'; simp only [PortCoreKind.bitReq] at hcl; rw [if_neg hv] at hcl
            intro idx
            rw [hfr_z _ (by intro h; cases h) (by intro h; cases h)
              (fun h => hv (by unfold portTv at h; injection h with h; injection h with h; exact (congrArg Sigma.fst h).symm))]
            exact hcl idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_pv _ (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_z _ (fun h => hu .x (by injection h with h; injection h))
          (fun h => hu .inp (by injection h with h; injection h)) (by unfold portTv; intro h; cases h),
        fun r => hfr_z _ (by intro h; cases h) (by intro h; cases h) (by unfold portTv; intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- .cSing: τ = L .c_, br = none
    rcases hgeom with ⟨rfl, hc, hqs, hxin, hhe, htin, htq⟩
    have hmem := h1.1; rw [hpref .c_] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact bit_not_swants_port_c hk hacc hpad hf hw_ne h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = L .h → .eSing.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl hhe hc
      have hne_he : μ.val (L .h) ≠ L .h := by rw [hhe]; exact fun h => by cases hinj h
      refine Or.inl ⟨.eSing, L .e,
        ⟨rfl, by rw [← hhe]; exact blockingMove_apply_old μ hc hne hneq hne_he,
         by rw [hfr_in .q (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hqs],
         by rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hxin],
         blockingMove_apply_right μ hne hneq,
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => hsem,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- .eSing: τ = L .e, br = none
    rcases hgeom with ⟨rfl, he, hqs, hxin, hhc, htin, htq⟩
    have hmem := h1.1; rw [hpref .e] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | (rfl | rfl)) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .e] ++ padBlock Φ k 1)
        (by rw [hpref .h, hhc]; simp [portPref, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- w = L .q → loop back to .sSing.
      obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl hqs he
      have hne_qs : μ.val (L .q) ≠ L .q := by rw [hqs]; exact fun h => by cases hinj h
      refine Or.inl ⟨.sSing, L .s,
        ⟨rfl, by rw [← hqs]; exact blockingMove_apply_old μ he hne hneq hne_qs,
         by rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hxin],
         by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hhc],
         blockingMove_apply_left μ hne hneq,
         ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
          by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
         ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
          by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
        fun hsem => by
          simp only [PortCoreSem] at hsem ⊢
          cases kind
          · exact hsem.2
          · exact hsem.2
          · intro w' hw'; rw [hsem]; simp [Function.update, hw']
          · intro w' hw'; rw [hsem]; simp [Function.update, hw'],
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun pv hpv => by rcases hpv with rfl | rfl | rfl <;> exact hfr_in _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · -- w = L .d
      rcases hd_mode with ⟨_, hdo⟩ | ⟨_, hde⟩
      · -- PortActive exit to .out.
        obtain ⟨hfr_out, hfr_in⟩ := hfr_local rfl rfl hdo he
        have hne_do : μ.val (L .d) ≠ L .d := by rw [hdo]; exact fun h => by cases hinj h
        refine Or.inr ⟨rfl, hdo, by rw [← hdo]; exact blockingMove_apply_old μ he hne hneq hne_do,
          blockingMove_apply_right μ hne hneq,
          by rw [hfr_in .q (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hqs],
          by rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hxin],
          by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hhc],
          hfr_in .ent (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
          ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
           by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
          ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
           by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
          fun r => hfr_out _ (fun _ h => by cases h)⟩
      · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .e] ++ padBlock Φ k 1 ++ [L .out] ++ padBlock Φ k 2)
          (by rw [hpref .d, hde]; simp [portPref, L, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
/-- Step lemma for `PortActive` when `div = none` and `br` is not `.inOnly`/`.cOnly`. -/
theorem portActive_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (compileProg Φ)} (hf : findPort (compileProg Φ) v kind slot = some f)
    {caller ret : QBFV Φ k}
    (hpref : ∀ pv, qbfPref Φ k (.inl (.mod (f pv))) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pv)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hpa : PortActive Φ k v kind slot caller (fun p => .inl (.mod (f p))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      PortActive Φ k v kind slot caller (fun p => .inl (.mod (f p))) none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (br = none ∧ τ = .inl (.mod (f .out)) ∧ w = ret ∧ ModSound (.port v kind slot) a_in a ∧
      μ.val (.inl (.mod (f .out))) = .inl (.mod (f .out)) ∧
      μ.val (.inl (.mod (f .ent))) = caller ∧ μ.val (.inl (.mod (f .d))) = .inl (.mod (f .e)) ∧
      μ.val (.inl (.mod (f .q))) = .inl (.mod (f .s)) ∧ μ.val (.inl (.mod (f .x))) = .inl (.mod (f .inp)) ∧
      μ.val (.inl (.mod (f .h))) = .inl (.mod (f .c_)) ∧
      SinkRest (fun t => .inl (.mod (f (.tin t)))) μ ∧ SinkRest (fun t => .inl (.mod (f (.tq t)))) μ) := by
  intro μ'
  set L : PortV → QBFV Φ k := fun p => .inl (.mod (f p))
  have hinj : Function.Injective L := fun p1 p2 h =>
    findPort_injective (compileProg Φ) v kind slot hf (by injection h with h; injection h)
  rcases hpa with ⟨hent, ⟨_, rfl, hms, rfl, hout, hde, hqs, hxin, hhc, htin, htq⟩ | ⟨hdo, pk, hgeom, hsem, rfl, _⟩⟩
  · -- Branch 1: τ = L .out
    have hmem := h1.1; rw [hpref .out] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact not_swants_of_before hk (l1 := [L .ent] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1)
        (l3 := padBlock Φ k 2) (by rw [hpref .d, hde]; simp [portPref, L, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exact Or.inr ⟨rfl, rfl, rfl, hms, hout, hent, hde, hqs, hxin, hhc, htin, htq⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- Branch 2: PortCoreGeom
    have hpk_cases : (pk = .sSing ∨ pk = .inSing ∨ pk = .tinCyc ∨ pk = .hSing) ∨
        (pk = .qSing ∨ pk = .tqCyc ∨ pk = .xSing ∨ pk = .cSing ∨ pk = .eSing) := by
      cases pk
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; have := hbr_nb _ rfl; cases this
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; have := hbr_nb _ rfl; cases this
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rcases hpk_cases with hp1 | hp2
    · rcases portCore_step_part1 hk hf hpref hp1 hacc hpad hgeom (Or.inl ⟨hent, hdo⟩) hbit h1 h2 hne hneq with
        ⟨pk', τ', hgeom', hsem_imp, hbit', hfr_ed, hfr_mod, hfr_root⟩ | ⟨_, hde, _⟩
      · exact Or.inl ⟨pk'.bitReq ⟨v, kind, slot⟩, τ',
          ⟨by rw [hfr_ed .ent (Or.inl rfl), hent],
           Or.inr ⟨by rw [hfr_ed .d (Or.inr (Or.inl rfl)), hdo], pk', hgeom', hsem_imp hsem, rfl, fun _ => rfl⟩⟩,
          hbit', hfr_mod, hfr_root⟩
      · exfalso; rw [hdo] at hde; exact by cases hinj hde
    · rcases portCore_step_part2 hk hf hpref hp2 hacc hpad hgeom (Or.inl ⟨hent, hdo⟩) hbit hw_ne h1 h2 hne hneq with
        ⟨pk', τ', hgeom', hsem_imp, hbit', hfr_ed, hfr_mod, hfr_root⟩ |
        ⟨rfl, _, hout', hde', hqs', hxin', hhc', hent', htin', htq', hbit', hfr_mod, hfr_root⟩
      · exact Or.inl ⟨pk'.bitReq ⟨v, kind, slot⟩, τ',
          ⟨by rw [hfr_ed .ent (Or.inl rfl), hent],
           Or.inr ⟨by rw [hfr_ed .d (Or.inr (Or.inl rfl)), hdo], pk', hgeom', hsem_imp hsem, rfl, fun _ => rfl⟩⟩,
          hbit', hfr_mod, hfr_root⟩
      · have hms : ModSound (.port v kind slot) a_in a := by
          simp only [PortCoreSem] at hsem; cases kind <;> exact hsem
        exact Or.inl ⟨none, L .out,
          ⟨by rw [hent', hent], Or.inl ⟨rfl, rfl, hms, rfl, hout', hde', hqs', hxin', hhc', htin', htq'⟩⟩,
          hbit', hfr_mod, hfr_root⟩

/-- Step lemma for `PortUnwind` when `div = none` and `br` is not `.inOnly`/`.cOnly`. -/
theorem portUnwind_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {f : PortV → ModV (compileProg Φ)} (hf : findPort (compileProg Φ) v kind slot = some f)
    {caller ret : QBFV Φ k}
    (hpref : ∀ pv, qbfPref Φ k (.inl (.mod (f pv))) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) (fun p => .inl (.mod (f p))) pv)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hpu : PortUnwind Φ k v kind slot ret (fun p => .inl (.mod (f p))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      PortUnwind Φ k v kind slot ret (fun p => .inl (.mod (f p))) none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ pv, u ≠ f pv) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    -- Return to caller (from Branch 1, τ = L .ent, w = caller): becomes PortReturned
    (br = none ∧ τ = .inl (.mod (f .ent)) ∧ w = caller ∧ ModSound (.port v kind slot) a_in a ∧
      μ.val (.inl (.mod (f .ent))) = .inl (.mod (f .ent)) ∧ μ.val (.inl (.mod (f .out))) = ret ∧
      μ.val (.inl (.mod (f .d))) = .inl (.mod (f .e)) ∧ μ.val (.inl (.mod (f .q))) = .inl (.mod (f .s)) ∧
      μ.val (.inl (.mod (f .x))) = .inl (.mod (f .inp)) ∧ μ.val (.inl (.mod (f .h))) = .inl (.mod (f .c_)) ∧
      SinkRest (fun t => .inl (.mod (f (.tin t)))) μ ∧ SinkRest (fun t => .inl (.mod (f (.tq t)))) μ) ∨
    -- Finish unwinding to PortRestState (from Branch 2, τ = L .d, w = L .out): frees ret.
    (br = none ∧ τ = .inl (.mod (f .d)) ∧ w = .inl (.mod (f .out)) ∧ ModSound (.port v kind slot) a_in a ∧
      PortRestState (fun p => .inl (.mod (f p))) μ' ∧
      (ret ≠ .inl (.mod (f .out)) → μ'.val ret = ret) ∧
      BitInv Φ k a none none ret μ' ∧
      (∀ z : QBFV Φ k, (∀ pv, z ≠ .inl (.mod (f pv))) → z ≠ ret → μ'.val z = μ.val z)) := by
  intro μ'
  set L : PortV → QBFV Φ k := fun p => .inl (.mod (f p))
  have hinj : Function.Injective L := fun p1 p2 h =>
    findPort_injective (compileProg Φ) v kind slot hf (by injection h with h; injection h)
  rcases hpu with ⟨hms, hout, ⟨_, rfl, rfl, hent, hde, hqs, hxin, hhc, htin, htq⟩ |
    ⟨_, rfl, rfl, hd, hes, hxin, hhc, heq, htin, htq⟩ | ⟨hde, pk, hgeom, rfl, _⟩⟩
  · -- Branch 1: τ = L .ent
    have hmem := h1.1; rw [hpref .ent] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0) | rfl) | hp1) | rfl) | hp2)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hms, hent, hout, hde, hqs, hxin, hhc, htin, htq⟩)
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exfalso; exact not_swants_of_first hk (tl := padBlock0m1 Φ k ++ [L .ent, L .x] ++ padBlock Φ k 1)
        (by rw [hpref .s, match_symm hqs]; simp [portPref, L, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · -- w = L .d → enter PortCoreGeom .eSing.
      have hfr_out : ∀ z : QBFV Φ k, (∀ pv, z ≠ L pv) → μ'.val z = μ.val z := fun z hz =>
        blockingMove_apply_other' μ hent hne hneq (hz .ent) (hz .d) (by rw [hde]; exact hz .e)
      have hfr_in : ∀ pv : PortV, pv ≠ .ent → pv ≠ .d → pv ≠ .e → μ'.val (L pv) = μ.val (L pv) :=
        fun pv h1' h2' h3' => blockingMove_apply_other' μ hent hne hneq (fun h => h1' (hinj h))
          (fun h => h2' (hinj h)) (by rw [hde]; exact fun h => h3' (hinj h))
      have hne_de : μ.val (L .d) ≠ L .d := by rw [hde]; exact fun h => by cases hinj h
      exact Or.inl ⟨none, L .e, ⟨hms, by rw [hfr_in .out (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hout],
          Or.inr (Or.inr ⟨blockingMove_apply_right μ hne hneq, .eSing,
            ⟨rfl, by rw [← hde]; exact blockingMove_apply_old μ hent hne hneq hne_de,
             by rw [hfr_in .q (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hqs],
             by rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hxin],
             by rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hhc],
             ⟨by rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.1],
              by rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htin.2]⟩,
             ⟨by rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.1],
              by rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), htq.2]⟩⟩,
            rfl, fun _ => rfl⟩)⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_out _ (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr_out _ (fun pv h => hu pv (by injection h with h; injection h)),
        fun r => hfr_out _ (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  · -- Branch 2: τ = L .d
    have hmem := h1.1; rw [hpref .d] at hmem
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0) | rfl) | hp1) | rfl) | hp2)
    · exfalso; exact not_swants_of_before hk (l1 := [caller] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1)
        (l3 := padBlock Φ k 2) (by rw [hpref .ent, hes]; simp [portPref, L, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exfalso; exact not_swants_of_before hk (l1 := [L .h] ++ padBlock Φ k 0) (l2 := [])
        (l3 := padBlock Φ k 1) (by rw [hpref .e, heq]; simp [portPref, L, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · -- w = L .out → PortRestState, freeing ret.
      have hfr_z : ∀ z : QBFV Φ k, z ≠ L .d → z ≠ L .out → z ≠ ret → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hd hne hneq h1' h2' (by rw [hout]; exact h3')
      have hfr_in : ∀ pv : PortV, pv ≠ .d → pv ≠ .out → L pv ≠ ret → μ'.val (L pv) = μ.val (L pv) :=
        fun pv h1' h2' h3' => hfr_z (L pv) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) h3'
      -- Note: since μ(L .out) = ret and μ(L pv) ∈ L for pv ≠ .out, L pv ≠ ret for pv ≠ .out.
      have hne_ret : ∀ pv : PortV, pv ≠ .out → L pv ≠ ret := by
        intro pv hpv heq'; have := match_symm hout; rw [← heq'] at this
        have h1' : μ.val (L pv) = L .out := this
        cases pv
        · rw [hes] at h1'; cases hinj h1'
        · rw [match_symm hes] at h1'; cases hinj h1'
        · rw [hxin] at h1'; cases hinj h1'
        · rw [match_symm hxin] at h1'; cases hinj h1'
        · rw [hhc] at h1'; cases hinj h1'
        · rw [match_symm hhc] at h1'; cases hinj h1'
        · rw [heq] at h1'; cases hinj h1'
        · rw [match_symm heq] at h1'; cases hinj h1'
        · rw [hd] at h1'; cases hinj h1'
        · exact hpv rfl
        · rename_i t; cases t
          · rw [htin.1] at h1'; cases hinj h1'
          · rw [match_symm htin.1] at h1'; cases hinj h1'
          · rw [htin.2] at h1'; cases hinj h1'
          · rw [match_symm htin.2] at h1'; cases hinj h1'
        · rename_i t; cases t
          · rw [htq.1] at h1'; cases hinj h1'
          · rw [match_symm htq.1] at h1'; cases hinj h1'
          · rw [htq.2] at h1'; cases hinj h1'
          · rw [match_symm htq.2] at h1'; cases hinj h1'
      have hrest : PortRestState L μ' := by
        intro pv; cases pv
        · rw [hfr_in .ent (by intro h; cases h) (by intro h; cases h) (hne_ret .ent (by intro h; cases h)), hes]; rfl
        · rw [hfr_in .s (by intro h; cases h) (by intro h; cases h) (hne_ret .s (by intro h; cases h)), match_symm hes]; rfl
        · rw [hfr_in .x (by intro h; cases h) (by intro h; cases h) (hne_ret .x (by intro h; cases h)), hxin]; rfl
        · rw [hfr_in .inp (by intro h; cases h) (by intro h; cases h) (hne_ret .inp (by intro h; cases h)), match_symm hxin]; rfl
        · rw [hfr_in .h (by intro h; cases h) (by intro h; cases h) (hne_ret .h (by intro h; cases h)), hhc]; rfl
        · rw [hfr_in .c_ (by intro h; cases h) (by intro h; cases h) (hne_ret .c_ (by intro h; cases h)), match_symm hhc]; rfl
        · rw [hfr_in .e (by intro h; cases h) (by intro h; cases h) (hne_ret .e (by intro h; cases h)), heq]; rfl
        · rw [hfr_in .q (by intro h; cases h) (by intro h; cases h) (hne_ret .q (by intro h; cases h)), match_symm heq]; rfl
        · exact blockingMove_apply_left μ hne hneq
        · exact blockingMove_apply_right μ hne hneq
        · rename_i t; cases t
          · rw [hfr_in (.tin .d) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tin .d) (by intro h; cases h)), htin.1]; rfl
          · rw [hfr_in (.tin .a) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tin .a) (by intro h; cases h)), match_symm htin.1]; rfl
          · rw [hfr_in (.tin .b) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tin .b) (by intro h; cases h)), htin.2]; rfl
          · rw [hfr_in (.tin .c) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tin .c) (by intro h; cases h)), match_symm htin.2]; rfl
        · rename_i t; cases t
          · rw [hfr_in (.tq .d) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tq .d) (by intro h; cases h)), htq.1]; rfl
          · rw [hfr_in (.tq .a) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tq .a) (by intro h; cases h)), match_symm htq.1]; rfl
          · rw [hfr_in (.tq .b) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tq .b) (by intro h; cases h)), htq.2]; rfl
          · rw [hfr_in (.tq .c) (by intro h; cases h) (by intro h; cases h) (hne_ret (.tq .c) (by intro h; cases h)), match_symm htq.2]; rfl
      have hret_nb : ∀ b : BitV Φ, (.inl (.bit b) : QBFV Φ k) ≠ ret := by
        intro b heq'; have hcl := hbit.2 b.1 b.2
        have h1' := match_symm hout; rw [← heq'] at h1'; rw [hcl] at h1'; cases h1'
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hms, hrest,
        fun hne_ro => by rw [← hout]; exact blockingMove_apply_old μ hd hne hneq (by rw [hout]; exact hne_ro),
        ⟨fun _ => rfl, fun v' idx => by rw [hfr_z _ (by intro h; cases h) (by intro h; cases h) (hret_nb _)]; exact hbit.2 v' idx⟩,
        fun z hz hzr => hfr_z z (hz .d) (hz .out) hzr⟩)
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  · -- Branch 3: PortCoreGeom
    have hpk_cases : (pk = .sSing ∨ pk = .inSing ∨ pk = .tinCyc ∨ pk = .hSing) ∨
        (pk = .qSing ∨ pk = .tqCyc ∨ pk = .xSing ∨ pk = .cSing ∨ pk = .eSing) := by
      cases pk
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; have := hbr_nb _ rfl; cases this
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; have := hbr_nb _ rfl; cases this
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rcases hpk_cases with hp1 | hp2
    · rcases portCore_step_part1 hk hf hpref (a_in := a_in) hp1 hacc hpad hgeom (Or.inr ⟨hout, hde⟩) hbit h1 h2 hne hneq with
        ⟨pk', τ', hgeom', _, hbit', hfr_ed, hfr_mod, hfr_root⟩ |
        ⟨rfl, _, hd', hes', hxin', hhc', heq', hout', htin', htq', hbit', hfr_mod, hfr_root⟩
      · exact Or.inl ⟨pk'.bitReq ⟨v, kind, slot⟩, τ',
          ⟨hms, by rw [hfr_ed .out (Or.inr (Or.inr rfl)), hout],
           Or.inr (Or.inr ⟨by rw [hfr_ed .d (Or.inr (Or.inl rfl)), hde], pk', hgeom', rfl, fun _ => rfl⟩)⟩,
          hbit', hfr_mod, hfr_root⟩
      · exact Or.inl ⟨none, L .d,
          ⟨hms, by rw [hout', hout], Or.inr (Or.inl ⟨rfl, rfl, rfl, hd', hes', hxin', hhc', heq', htin', htq'⟩)⟩,
          hbit', hfr_mod, hfr_root⟩
    · rcases portCore_step_part2 hk hf hpref (a_in := a_in) hp2 hacc hpad hgeom (Or.inr ⟨hout, hde⟩) hbit hw_ne h1 h2 hne hneq with
        ⟨pk', τ', hgeom', _, hbit', hfr_ed, hfr_mod, hfr_root⟩ | ⟨_, hdo, _⟩
      · exact Or.inl ⟨pk'.bitReq ⟨v, kind, slot⟩, τ',
          ⟨hms, by rw [hfr_ed .out (Or.inr (Or.inr rfl)), hout],
           Or.inr (Or.inr ⟨by rw [hfr_ed .d (Or.inr (Or.inl rfl)), hde], pk', hgeom', rfl, fun _ => rfl⟩)⟩,
          hbit', hfr_mod, hfr_root⟩
      · exfalso; rw [hde] at hdo; exact by cases hinj hdo
/-- Helper: when `BitInv` has `br = none` and `μ(u) = ret` for a module vertex `u`, `ret` is not a bit vertex. -/
private theorem ret_ne_bit_of_mod {Φ : QBF} {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {τ ret : QBFV Φ k} {μ : Matching (QBFV Φ k)} {m : ModV (compileProg Φ)}
    (hbit : BitInv Φ k a none none τ μ) (hm : μ.val (.inl (.mod m)) = ret) :
    ∀ b : BitV Φ, (.inl (.bit b) : QBFV Φ k) ≠ ret := by
  intro b h
  have hcl := hbit.2 b.1 b.2
  have h1 := match_symm hm; rw [← h] at h1; rw [hcl] at h1; cases h1

/-- Helper for `modUnwind_step` on `.forallVar`. -/
private theorem modUnwind_step_forall {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ)
    (hmu : ModUnwind Φ k (.forallVar v s0 s1 body) ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      ModUnwind Φ k (.forallVar v s0 s1 body) ret lift none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV (.forallVar v s0 s1 body), u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (br = none ∧ τ = lift (.inl .ent) ∧ w = caller ∧ μ.val (lift (.inl .ent)) = lift (.inl .ent) ∧
      (∀ μ₁ : Matching (QBFV Φ k), μ₁.val (lift (.inl .ent)) = caller →
        (∀ u, u ≠ .inl .ent → μ₁.val (lift u) = μ.val (lift u)) →
        ModReturned Φ k (.forallVar v s0 s1 body) caller ret lift a_in a μ₁)) ∨
    (br = none ∧ ModSound (.forallVar v s0 s1 body) a_in a ∧
      ModQuietDiv Φ k (.forallVar v s0 s1 body) lift none a ret μ' ∧
      μ'.val ret = ret ∧ BitInv Φ k a none none ret μ' ∧
      (∀ z : QBFV Φ k, (∀ u : ModV (.forallVar v s0 s1 body), z ≠ lift u) → z ≠ ret → μ'.val z = μ.val z)) := by
  intro μ' lift
  set L : ForallV → QBFV Φ k := fun fv => lift (.inl fv)
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hmu with ⟨_, rfl, hms, hav, hp4, hdr, hbody, hp0, hp1, hp2, hp3, st⟩
  have hmk : ∀ (a1 a2 a3 : ForallV),
      τ = L a1 → w = L a2 → μ.val (L a1) = L a1 → μ.val (L a2) = L a3 →
      (∀ d : ForallV, (d = .de ∨ d = .mbt ∨ d = .mb0 ∨ d = .mb1) → d ≠ a1 ∧ d ≠ a2 ∧ d ≠ a3) →
      (∀ x : ForallV, x ≠ a1 → x ≠ a2 → x ≠ a3 → μ'.val (L x) = μ.val (L x)) ∧
      ForallDispRest L μ' ∧
      ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a (L a3) μ' ∧
      PortRestState (fun pv => lift (.inr (.inr (0, pv)))) μ' ∧
      PortRestState (fun pv => lift (.inr (.inr (1, pv)))) μ' ∧
      PortRestState (fun pv => lift (.inr (.inr (2, pv)))) μ' ∧
      PortRestState (fun pv => lift (.inr (.inr (3, pv)))) μ' ∧
      BitInv Φ k a none none (L a3) μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r))) := by
    intro a1 a2 a3 hτ hw h1s h23 hnd; subst hτ; subst hw
    have hfr : ∀ z : QBFV Φ k, z ≠ L a1 → z ≠ L a2 → z ≠ L a3 → μ'.val z = μ.val z :=
      fun z h1' h2' h3' => blockingMove_apply_other' μ h1s hne hneq h1' h2' (by rw [h23]; exact h3')
    have hfr_m : ∀ u : ModV (.forallVar v s0 s1 body), u ≠ .inl a1 → u ≠ .inl a2 → u ≠ .inl a3 → μ'.val (lift u) = μ.val (lift u) :=
      fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
    have hfrL : ∀ x : ForallV, x ≠ a1 → x ≠ a2 → x ≠ a3 → μ'.val (L x) = μ.val (L x) :=
      fun x h1' h2' h3' => hfr_m (.inl x) (fun h => h1' (by cases h; rfl)) (fun h => h2' (by cases h; rfl)) (fun h => h3' (by cases h; rfl))
    have hd1 := hnd .de (Or.inl rfl); have hd2 := hnd .mbt (Or.inr (Or.inl rfl))
    have hd3 := hnd .mb0 (Or.inr (Or.inr (Or.inl rfl))); have hd4 := hnd .mb1 (Or.inr (Or.inr (Or.inr rfl)))
    exact ⟨hfrL,
      ⟨by rw [hfrL .de hd1.1 hd1.2.1 hd1.2.2, hdr.1], by rw [hfrL .mbt hd2.1 hd2.2.1 hd2.2.2, hdr.2.1],
       by rw [hfrL .mb0 hd3.1 hd3.2.1 hd3.2.2, hdr.2.2.1], by rw [hfrL .mb1 hd4.1 hd4.2.1 hd4.2.2, hdr.2.2.2]⟩,
      modQuietDiv_congr body (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ body hbody),
      portRestState_congr (fun pv => hfr_m (.inr (.inr (0, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) hp0,
      portRestState_congr (fun pv => hfr_m (.inr (.inr (1, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) hp1,
      portRestState_congr (fun pv => hfr_m (.inr (.inr (2, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) hp2,
      portRestState_congr (fun pv => hfr_m (.inr (.inr (3, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) hp3,
      ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
      fun u hu => hfr _ (fun h => hu (.inl a1) (by injection h with h; injection h))
        (fun h => hu (.inl a2) (by injection h with h; injection h))
        (fun h => hu (.inl a3) (by injection h with h; injection h)),
      fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  rcases st with ⟨rfl, hent, hm0, hm1, hm2, hm3⟩ | ⟨rfl, hm0, hent, hm1, hm2, hm3⟩ |
    ⟨rfl, hm1, hent, hm0, hm2, hm3⟩ | ⟨rfl, hm2, hent, hm0, hm1, hm3⟩ | ⟨rfl, hm3, hent, hm0, hm1, hm2⟩
  · -- τ = L .ent
    have hmem := h1.1; rw [E.hpref (.inl .ent)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0') | rfl) | hp1')
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hent, fun μ₁ h1' h2' =>
        ⟨hms, hav, h1', by rw [h2' (.inl (.p 4)) (by intro h; cases h), hp4],
         by rw [h2' (.inl (.m 0)) (by intro h; cases h), hm0], by rw [h2' (.inl (.m 1)) (by intro h; cases h), hm1],
         by rw [h2' (.inl (.m 2)) (by intro h; cases h), hm2], by rw [h2' (.inl (.m 3)) (by intro h; cases h), hm3],
         by rw [h2' (.inl .de) (by intro h; cases h), hdr.1], by rw [h2' (.inl .mbt) (by intro h; cases h), hdr.2.1],
         by rw [h2' (.inl .mb0) (by intro h; cases h), hdr.2.2.1], by rw [h2' (.inl .mb1) (by intro h; cases h), hdr.2.2.2],
         modQuietDiv_congr body (fun z => h2' (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ body hbody),
         portRestState_congr (fun pv => h2' (.inr (.inr (0, pv))) (by intro h; cases h)) hp0,
         portRestState_congr (fun pv => h2' (.inr (.inr (1, pv))) (by intro h; cases h)) hp1,
         portRestState_congr (fun pv => h2' (.inr (.inr (2, pv))) (by intro h; cases h)) hp2,
         portRestState_congr (fun pv => h2' (.inr (.inr (3, pv))) (by intro h; cases h)) hp3⟩⟩)
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk .ent (.p 0) (.m 0) rfl rfl hent (match_symm hm0) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 0), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm0]; exact blockingMove_apply_old μ hent hne hneq (by rw [match_symm hm0]; exact fun h => by cases hinj h),
          blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1],
          by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩)⟩, hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
  · -- τ = L (.m 0)
    have hmem := h1.1; rw [E.hpref (.inl (.m 0))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 1) ∨ w = L (.p 0)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 0) (.p 1) (.m 1) rfl rfl hm0 (match_symm hm1) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 1), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm1]; exact blockingMove_apply_old μ hm0 hne hneq (by rw [match_symm hm1]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent], blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩))⟩, hbit', hfm, hfr⟩
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 0) (.p 0) .ent rfl rfl hm0 (match_symm hent) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L .ent, ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inl ⟨rfl,
          by rw [← match_symm hent]; exact blockingMove_apply_old μ hm0 hne hneq (by rw [match_symm hent]; exact fun h => by cases hinj h),
          blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1],
          by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩⟩, hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- τ = L (.m 1)
    have hmem := h1.1; rw [E.hpref (.inl (.m 1))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 2) ∨ w = L (.p 1)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 1) (.p 2) (.m 2) rfl rfl hm1 (match_symm hm2) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 2), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm2]; exact blockingMove_apply_old μ hm1 hne hneq (by rw [match_symm hm2]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent],
          by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0], blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩)))⟩, hbit', hfm, hfr⟩
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 1) (.p 1) (.m 0) rfl rfl hm1 (match_symm hm0) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 0), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm0]; exact blockingMove_apply_old μ hm1 hne hneq (by rw [match_symm hm0]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent], blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩)⟩, hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- τ = L (.m 2)
    have hmem := h1.1; rw [E.hpref (.inl (.m 2))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 3) ∨ w = L (.p 2)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 2) (.p 3) (.m 3) rfl rfl hm2 (match_symm hm3) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 3), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
          by rw [← match_symm hm3]; exact blockingMove_apply_old μ hm2 hne hneq (by rw [match_symm hm3]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent],
          by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0],
          by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1], blockingMove_apply_left μ hne hneq⟩)))⟩, hbit', hfm, hfr⟩
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 2) (.p 2) (.m 1) rfl rfl hm2 (match_symm hm1) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 1), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm1]; exact blockingMove_apply_old μ hm2 hne hneq (by rw [match_symm hm1]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent],
          by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0], blockingMove_apply_left μ hne hneq,
          by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3]⟩))⟩, hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- τ = L (.m 3)
    have hmem := h1.1; rw [E.hpref (.inl (.m 3))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 4) ∨ w = L (.p 3)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · -- w = L (.p 4), μ(p4) = ret → ModQuietDiv (.forallVar ...), freeing ret.
      have hfr : ∀ z : QBFV Φ k, z ≠ L (.m 3) → z ≠ L (.p 4) → z ≠ ret → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm3 hne hneq h1' h2' (by rw [hp4]; exact h3')
      have hfr_m : ∀ u : ModV (.forallVar v s0 s1 body), u ≠ .inl (.m 3) → u ≠ .inl (.p 4) → μ'.val (lift u) = μ.val (lift u) :=
        fun u h1' h2' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (E.hret u)
      have hfrL : ∀ x : ForallV, x ≠ .m 3 → x ≠ .p 4 → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr_m (.inl x) (fun h => h1' (by cases h; rfl)) (fun h => h2' (by cases h; rfl))
      have hnb := ret_ne_bit_of_mod hbit hp4
      refine Or.inr (Or.inr ⟨rfl, hms,
        ⟨hav, by rw [hfrL .ent (by decide) (by decide), hent],
         by rw [hfrL (.m 0) (by decide) (by decide), hm0], by rw [hfrL (.m 1) (by decide) (by decide), hm1],
         by rw [hfrL (.m 2) (by decide) (by decide), hm2], blockingMove_apply_left μ hne hneq,
         by rw [hfrL .de (by decide) (by decide), hdr.1], by rw [hfrL .mbt (by decide) (by decide), hdr.2.1],
         by rw [hfrL .mb0 (by decide) (by decide), hdr.2.2.1], by rw [hfrL .mb1 (by decide) (by decide), hdr.2.2.2],
         modQuietDiv_congr body (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ body hbody),
         portRestState_congr (fun pv => hfr_m (.inr (.inr (0, pv))) (by intro h; cases h) (by intro h; cases h)) hp0,
         portRestState_congr (fun pv => hfr_m (.inr (.inr (1, pv))) (by intro h; cases h) (by intro h; cases h)) hp1,
         portRestState_congr (fun pv => hfr_m (.inr (.inr (2, pv))) (by intro h; cases h) (by intro h; cases h)) hp2,
         portRestState_congr (fun pv => hfr_m (.inr (.inr (3, pv))) (by intro h; cases h) (by intro h; cases h)) hp3⟩,
        by rw [← hp4]; exact blockingMove_apply_old μ hm3 hne hneq (by rw [hp4]; exact (E.hret (.inl (.p 4))).symm),
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (hnb _)]; exact hbit.2 v' idx⟩,
        fun z hz hzr => hfr z (hz (.inl (.m 3))) (hz (.inl (.p 4))) hzr⟩)
    · obtain ⟨hfrL, hdr', hb', h0', h1', h2', h3', hbit', hfm, hfr⟩ :=
        hmk (.m 3) (.p 3) (.m 2) rfl rfl hm3 (match_symm hm2) (by rintro d (rfl | rfl | rfl | rfl) <;> decide)
      exact Or.inl ⟨none, L (.m 2), ⟨rfl, rfl, hms, hav, by rw [hfrL (.p 4) (by decide) (by decide) (by decide), hp4],
        hdr', hb', h0', h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          by rw [← match_symm hm2]; exact blockingMove_apply_old μ hm3 hne hneq (by rw [match_symm hm2]; exact fun h => by cases hinj h),
          by rw [hfrL .ent (by decide) (by decide) (by decide), hent],
          by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0],
          by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1], blockingMove_apply_left μ hne hneq⟩)))⟩, hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
/-- Step lemma for `ModUnwind` when `div = none` and `br` is not `.inOnly`/`.cOnly`. -/
theorem modUnwind_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hmu : ModUnwind Φ k M ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      ModUnwind Φ k M ret lift none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV M, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (br = none ∧ τ = lift (ModV.ent M) ∧ w = caller ∧ μ.val (lift (ModV.ent M)) = lift (ModV.ent M) ∧
      (∀ μ₁ : Matching (QBFV Φ k), μ₁.val (lift (ModV.ent M)) = caller →
        (∀ u, u ≠ ModV.ent M → μ₁.val (lift u) = μ.val (lift u)) →
        ModReturned Φ k M caller ret lift a_in a μ₁)) ∨
    (br = none ∧ ModSound M a_in a ∧ ModQuietDiv Φ k M lift none a ret μ' ∧
      μ'.val ret = ret ∧ BitInv Φ k a none none ret μ' ∧
      (∀ z : QBFV Φ k, (∀ u : ModV M, z ≠ lift u) → z ≠ ret → μ'.val z = μ.val z)) := by
  intro μ' lift
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  cases M with
  | noop =>
    rcases hmu with ⟨_, rfl, hms, rfl, hent, hout⟩
    have hmem := h1.1; rw [E.hpref NoopV.ent] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hent, fun μ₁ h1' h2' => ⟨hms, h1', by rw [h2' NoopV.out (by intro h; cases h), hout]⟩⟩)
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ lift NoopV.ent → z ≠ lift NoopV.out → z ≠ ret → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hent hne hneq h1' h2' (by rw [hout]; exact h3')
      have hnb := ret_ne_bit_of_mod hbit hout
      exact Or.inr (Or.inr ⟨rfl, hms, blockingMove_apply_left μ hne hneq,
        by rw [← hout]; exact blockingMove_apply_old μ hent hne hneq (by rw [hout]; exact (E.hret NoopV.out).symm),
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (hnb _)]; exact hbit.2 v' idx⟩,
        fun z hz hzr => hfr z (hz NoopV.ent) (hz NoopV.out) hzr⟩)
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  | fail => exact False.elim hmu
  | port v kind slot =>
    have hf : findPort (compileProg Φ) v kind slot = some emb := E.hport v kind slot id (by simp [findPort])
    rcases portUnwind_step hk hf (fun pv => E.hpref pv) hbr_nb hacc hpad hmu hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpu', hbit', hfr_mod, hfr_root⟩ |
      ⟨rfl, rfl, rfl, hms, hent, hout, hde, hqs, hxin, hhc, htin, htq⟩ |
      ⟨rfl, _, _, hms, hrest, hret_sing, hbit', hfr_z⟩
    · exact Or.inl ⟨br', τ', hpu', hbit', hfr_mod, hfr_root⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hent, fun μ₁ h1' h2' =>
        ⟨by cases kind <;> exact hms, h1', by rw [h2' PortV.out (by intro h; cases h), hout],
         by rw [h2' PortV.d (by intro h; cases h), hde], by rw [h2' PortV.q (by intro h; cases h), hqs],
         by rw [h2' PortV.x (by intro h; cases h), hxin], by rw [h2' PortV.h (by intro h; cases h), hhc],
         sinkRest_congr (fun s => h2' (PortV.tin s) (by intro h; cases h)) htin,
         sinkRest_congr (fun s => h2' (PortV.tq s) (by intro h; cases h)) htq⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, hms, hrest, hret_sing (E.hret PortV.out).symm, hbit', hfr_z⟩)
  | seq2 m0 m1 =>
    set L : SeqV → QBFV Φ k := fun s => lift (.inl s)
    rcases hmu with ⟨_, rfl, hms, hp2, hq0, hq1,
      ⟨rfl, hent, hm0, hm1⟩ | ⟨rfl, hm0, hent, hm1⟩ | ⟨rfl, hm1, hent, hm0⟩⟩
    · have hmem := h1.1; rw [E.hpref (.inl .ent)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((rfl | hp0) | rfl) | hp1)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hent, fun μ₁ h1' h2' =>
          ⟨hms, h1', by rw [h2' (.inl .p2) (by intro h; cases h), hp2],
           by rw [h2' (.inl .m0) (by intro h; cases h), hm0], by rw [h2' (.inl .m1) (by intro h; cases h), hm1],
           modQuietDiv_congr m0 (fun z => h2' (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
           modQuietDiv_congr m1 (fun z => h2' (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩⟩)
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · have hp0 := match_symm hm0
        have hfr : ∀ z : QBFV Φ k, z ≠ L .ent → z ≠ L .p0 → z ≠ L .m0 → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hent hne hneq h1' h2' (by rw [hp0]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .ent → u ≠ .inl .p0 → u ≠ .inl .m0 → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .m0, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .p2) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hp2],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inr (Or.inl ⟨rfl, by rw [← hp0]; exact blockingMove_apply_old μ hent hne hneq (by rw [hp0]; exact fun h => by cases hinj h),
              blockingMove_apply_left μ hne hneq, by rw [hfr_m (.inl .m1) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hm1]⟩)⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .ent) (by injection h with h; injection h)) (fun h => hu (.inl .p0) (by injection h with h; injection h)) (fun h => hu (.inl .m0) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · have hmem := h1.1; rw [E.hpref (.inl .m0)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · have hp1 := match_symm hm1
        have hfr : ∀ z : QBFV Φ k, z ≠ L .m0 → z ≠ L .p1 → z ≠ L .m1 → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm0 hne hneq h1' h2' (by rw [hp1]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m0 → u ≠ .inl .p1 → u ≠ .inl .m1 → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .m1, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .p2) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hp2],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inr (Or.inr ⟨rfl, by rw [← hp1]; exact blockingMove_apply_old μ hm0 hne hneq (by rw [hp1]; exact fun h => by cases hinj h),
              by rw [hfr_m (.inl .ent) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hent], blockingMove_apply_left μ hne hneq⟩)⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .m0) (by injection h with h; injection h)) (fun h => hu (.inl .p1) (by injection h with h; injection h)) (fun h => hu (.inl .m1) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · have hp0 := match_symm hent
        have hfr : ∀ z : QBFV Φ k, z ≠ L .m0 → z ≠ L .p0 → z ≠ L .ent → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm0 hne hneq h1' h2' (by rw [hp0]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m0 → u ≠ .inl .p0 → u ≠ .inl .ent → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .ent, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .p2) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hp2],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inl ⟨rfl, by rw [← hp0]; exact blockingMove_apply_old μ hm0 hne hneq (by rw [hp0]; exact fun h => by cases hinj h),
              blockingMove_apply_left μ hne hneq, by rw [hfr_m (.inl .m1) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hm1]⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .m0) (by injection h with h; injection h)) (fun h => hu (.inl .p0) (by injection h with h; injection h)) (fun h => hu (.inl .ent) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · have hmem := h1.1; rw [E.hpref (.inl .m1)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · have hfr : ∀ z : QBFV Φ k, z ≠ L .m1 → z ≠ L .p2 → z ≠ ret → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm1 hne hneq h1' h2' (by rw [hp2]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m1 → u ≠ .inl .p2 → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (E.hret u)
        have hnb := ret_ne_bit_of_mod hbit hp2
        exact Or.inr (Or.inr ⟨rfl, hms,
          ⟨by rw [hfr_m (.inl .ent) (by intro h; cases h) (by intro h; cases h), hent], by rw [hfr_m (.inl .m0) (by intro h; cases h) (by intro h; cases h), hm0],
           blockingMove_apply_left μ hne hneq,
           modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
           modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩,
          by rw [← hp2]; exact blockingMove_apply_old μ hm1 hne hneq (by rw [hp2]; exact (E.hret (.inl .p2)).symm),
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (hnb _)]; exact hbit.2 v' idx⟩,
          fun z hz hzr => hfr z (hz (.inl .m1)) (hz (.inl .p2)) hzr⟩)
      · have hp1 := match_symm hm0
        have hfr : ∀ z : QBFV Φ k, z ≠ L .m1 → z ≠ L .p1 → z ≠ L .m0 → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm1 hne hneq h1' h2' (by rw [hp1]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m1 → u ≠ .inl .p1 → u ≠ .inl .m0 → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .m0, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .p2) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hp2],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inr (Or.inl ⟨rfl, by rw [← hp1]; exact blockingMove_apply_old μ hm1 hne hneq (by rw [hp1]; exact fun h => by cases hinj h),
              by rw [hfr_m (.inl .ent) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hent], blockingMove_apply_left μ hne hneq⟩)⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .m1) (by injection h with h; injection h)) (fun h => hu (.inl .p1) (by injection h with h; injection h)) (fun h => hu (.inl .m0) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  | choice m0 m1 =>
    set L : ChoiceV → QBFV Φ k := fun c => lift (.inl c)
    rcases hmu with ⟨_, rfl, hms, hout, hq0, hq1, ⟨rfl, hent, hinp⟩ | ⟨rfl, hm, hent⟩⟩
    · have hmem := h1.1; rw [E.hpref (.inl .ent)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((rfl | hp0) | rfl) | hp1)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hent, fun μ₁ h1' h2' =>
          ⟨hms, h1', by rw [h2' (.inl .out) (by intro h; cases h), hout], by rw [h2' (.inl .inp) (by intro h; cases h), hinp],
           modQuietDiv_congr m0 (fun z => h2' (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
           modQuietDiv_congr m1 (fun z => h2' (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩⟩)
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · have hfr : ∀ z : QBFV Φ k, z ≠ L .ent → z ≠ L .inp → z ≠ L .m → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hent hne hneq h1' h2' (by rw [hinp]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .ent → u ≠ .inl .inp → u ≠ .inl .m → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .m, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .out) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hout],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inr ⟨rfl, by rw [← hinp]; exact blockingMove_apply_old μ hent hne hneq (by rw [hinp]; exact fun h => by cases hinj h),
              blockingMove_apply_left μ hne hneq⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .ent) (by injection h with h; injection h)) (fun h => hu (.inl .inp) (by injection h with h; injection h)) (fun h => hu (.inl .m) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · have hmem := h1.1; rw [E.hpref (.inl .m)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · have hfr : ∀ z : QBFV Φ k, z ≠ L .m → z ≠ L .out → z ≠ ret → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm hne hneq h1' h2' (by rw [hout]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m → u ≠ .inl .out → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (E.hret u)
        have hnb := ret_ne_bit_of_mod hbit hout
        exact Or.inr (Or.inr ⟨rfl, hms,
          ⟨by rw [hfr_m (.inl .ent) (by intro h; cases h) (by intro h; cases h), hent], blockingMove_apply_left μ hne hneq,
           modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
           modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩,
          by rw [← hout]; exact blockingMove_apply_old μ hm hne hneq (by rw [hout]; exact (E.hret (.inl .out)).symm),
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (hnb _)]; exact hbit.2 v' idx⟩,
          fun z hz hzr => hfr z (hz (.inl .m)) (hz (.inl .out)) hzr⟩)
      · have hinp := match_symm hent
        have hfr : ∀ z : QBFV Φ k, z ≠ L .m → z ≠ L .inp → z ≠ L .ent → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hm hne hneq h1' h2' (by rw [hinp]; exact h3')
        have hfr_m : ∀ u, u ≠ .inl .m → u ≠ .inl .inp → u ≠ .inl .ent → μ'.val (lift u) = μ.val (lift u) :=
          fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
        exact Or.inl ⟨none, L .ent, ⟨rfl, rfl, hms, by rw [hfr_m (.inl .out) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hout],
            modQuietDiv_congr m0 (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
            modQuietDiv_congr m1 (fun z => hfr_m (.inr (.inr z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1),
            Or.inl ⟨rfl, by rw [← hinp]; exact blockingMove_apply_old μ hm hne hneq (by rw [hinp]; exact fun h => by cases hinj h),
              blockingMove_apply_right μ hne hneq⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun u hu => hfr _ (fun h => hu (.inl .m) (by injection h with h; injection h)) (fun h => hu (.inl .inp) (by injection h with h; injection h)) (fun h => hu (.inl .ent) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  | forallVar v s0 s1 body => exact modUnwind_step_forall hk E hpad hmu hbit h1 h2 hne hneq

/-- One-way gate lemma: if `w`'s preference list starts with `a :: b :: tl` and `μ(w) = b`,
    then `w` does NOT strictly `k`-want `a` (since `1 + k ≤ 2` fails for `k ≥ 2`). -/
theorem not_swants_of_second {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    {w a b : QBFV Φ k} {tl : List (QBFV Φ k)}
    (hp : qbfPref Φ k w = a :: b :: tl) (hm : μ.val w = b) :
    ¬ SWants Φ hk μ w a := by
  rintro ⟨_, hgap⟩
  have h1 : qbfRank Φ hk w a = 1 := by
    simpa using qbfRank_pos hk (l1 := []) (l2 := b :: tl) (by simpa using hp)
  have h2 : qbfRank Φ hk w (μ.val w) ≤ 2 := by
    rw [hm]
    by_cases hab : a = b
    · subst hab; rw [h1]; omega
    · have := qbfRank_pos hk (l1 := [a]) (l2 := tl) (by simpa using hp)
      simpa using le_of_eq this
  omega

/-- A quiet port (`PortRestState`) never strictly `k`-wants `ret` at its `.out` vertex. -/
theorem portRest_out_not_swants_ret {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hp : qbfPref Φ k (lift .out) =
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift .out)
    (hrest : PortRestState lift μ) :
    ¬ SWants Φ hk μ (lift .out) ret := by
  have ho : μ.val (lift .out) = lift .d := hrest .out
  exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1)
    (by rw [hp, ho]; simp [portPref, List.append_assoc])

/-- A quiet module (`ModQuietDiv ... none`) never strictly `k`-wants `ret` at its `ModV.out` vertex. -/
theorem modQuiet_out_not_swants_ret {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {a : Fin Φ.qprefix.length → Bool} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hq : ModQuietDiv Φ k M (fun z => .inl (.mod (emb z))) none a τ μ) :
    ¬ SWants Φ hk μ (.inl (.mod (emb (ModV.out M)))) ret := by
  cases M with
  | noop =>
    dsimp only [ModV.out]
    exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1)
      (by rw [E.hpref NoopV.out, match_symm hq]; simp [modPref, List.append_assoc])
  | fail =>
    dsimp only [ModV.out]
    exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1)
      (by rw [E.hpref FailV.out, match_symm hq.2.1]; simp [modPref, List.append_assoc])
  | port v kind slot =>
    dsimp only [ModV.out]
    have hp : PortRestState (fun pv => .inl (.mod (emb pv))) μ := by simpa [ModQuietDiv, PortQuietDiv] using hq
    exact portRest_out_not_swants_ret hk (E.hpref PortV.out) hp
  | seq2 m0 m1 =>
    dsimp only [ModV.out]
    exact not_swants_of_before hk (l1 := [.inl (.mod (emb (.inr (.inr (ModV.out m1)))))] ++ padBlock Φ k 0)
      (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
      (by rw [E.hpref (.inl .p2), match_symm hq.2.2.1]; simp [modPref, List.append_assoc])
  | choice m0 m1 =>
    dsimp only [ModV.out]
    exact not_swants_of_before hk
      (l1 := [.inl (.mod (emb (.inr (.inl (ModV.out m0))))), .inl (.mod (emb (.inr (.inr (ModV.out m1)))))] ++ padBlock Φ k 0)
      (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
      (by rw [E.hpref (.inl .out), match_symm hq.2.1]; simp [modPref, List.append_assoc])
  | forallVar v s0 s1 body =>
    dsimp only [ModV.out]
    have hp4 : μ.val (.inl (.mod (emb (.inl (.p 4))))) = .inl (.mod (emb (.inl (.m 3)))) := match_symm hq.2.2.2.2.2.1
    exact not_swants_of_before hk
      (l1 := [.inl (.mod (emb (.inr (.inr (3, .out)))))] ++ padBlock Φ k 0)
      (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
      (by rw [show (⟨4, by decide⟩ : Fin 5) = 4 from rfl, E.hpref (.inl (.p 4)), hp4]; simp [modPref, List.append_assoc])

/-- Helper for `forallDispStage_step`: Branch B (unwinding the dispatcher back to `L pr`). -/
private theorem forallDispStage_step_partB {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : (val = false ∧ pc = .p 0 ∧ mc = .m 0 ∧ pr = .p 1 ∧ mbm = .mb0 ∧ om = .o0 ∧
              mbo = .mb1 ∧ oo = .o1 ∧ im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ kother = .r1 ∧ smain = s0 ∧ sother = s1) ∨
            (val = true ∧ pc = .p 2 ∧ mc = .m 2 ∧ pr = .p 3 ∧ mbm = .mb1 ∧ om = .o1 ∧
              mbo = .mb0 ∧ oo = .o0 ∧ im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ kother = .r0 ∧ smain = s1 ∧ sother = s0))
    {a_stage a : Fin Φ.qprefix.length → Bool} {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ)
    (hpm_other : (val = false → μ.val (.inl (.mod (emb (.inl (.m 1))))) = .inl (.mod (emb (.inl (.p 2))))) ∧
                 (val = true → μ.val (.inl (.mod (emb (.inl (.m 0))))) = .inl (.mod (emb (.inl (.p 0))))))
    (hav : a v = val)
    (hms : ModSound body a_stage a)
    (hom : μ.val (.inl (.mod (emb (.inl om)))) = .inl (.mod (emb (.inl pr))))
    (hmbo : μ.val (.inl (.mod (emb (.inl mbo)))) = .inl (.mod (emb (.inl oo))))
    (hqAll : ModQuietDiv Φ k body (fun z => .inl (.mod (emb (.inr (.inl z))))) none a τ μ ∧
      PortQuietDiv Φ k v .r0 s0 (fun pv => .inl (.mod (emb (.inr (.inr (0, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .r1 s1 (fun pv => .inl (.mod (emb (.inr (.inr (1, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .f01 0 (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .f10 0 (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) none τ μ)
    (hb : (τ = .inl (.mod (emb (.inl mc))) ∧ μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl mc))) ∧
            μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl pc))) ∧
            μ.val (.inl (.mod (emb (.inl .di)))) = .inl (.mod (emb (.inl .mbt))) ∧
            μ.val (.inl (.mod (emb (.inl .be)))) = .inl (.mod (emb (.inl mbm)))) ∨
          (τ = .inl (.mod (emb (.inl .de))) ∧ μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl .de))) ∧
            μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pc))) ∧
            μ.val (.inl (.mod (emb (.inl .di)))) = .inl (.mod (emb (.inl .mbt))) ∧
            μ.val (.inl (.mod (emb (.inl .be)))) = .inl (.mod (emb (.inl mbm)))) ∨
          (τ = .inl (.mod (emb (.inl .mbt))) ∧ μ.val (.inl (.mod (emb (.inl .mbt)))) = .inl (.mod (emb (.inl .mbt))) ∧
            μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pc))) ∧
            μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl .di))) ∧
            μ.val (.inl (.mod (emb (.inl .be)))) = .inl (.mod (emb (.inl mbm)))) ∨
          (τ = .inl (.mod (emb (.inl mbm))) ∧ μ.val (.inl (.mod (emb (.inl mbm)))) = .inl (.mod (emb (.inl mbm))) ∧
            μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pc))) ∧
            μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl .di))) ∧
            μ.val (.inl (.mod (emb (.inl .mbt)))) = .inl (.mod (emb (.inl .be)))))
    (hbit : BitInv Φ k a none none τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    let L := fun f => lift (.inl f)
    (∃ τ', ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo im io kmain kother smain sother
        none a_stage a none τ' μ' (ModActive Φ k body (L .di) (L .be) (fun z => lift (.inr (.inl z))) none a_stage a none τ' μ') ∧
      BitInv Φ k a none none τ' μ' ∧
      (∀ x : ForallV, x ≠ mc → x ≠ pc → x ≠ pr → x ≠ .de → x ≠ .di → x ≠ .mbt → x ≠ .be → x ≠ mbm → x ≠ om → μ'.val (L x) = μ.val (L x)) ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV (.forallVar v s0 s1 body), u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (ForallDispRest L μ' ∧ μ'.val (L mc) = L pc ∧ μ'.val (L pr) = L pr ∧
      ModSound body a_stage a ∧ a v = val ∧
      ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a (L pr) μ' ∧
      PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none (L pr) μ' ∧
      PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none (L pr) μ' ∧
      PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) none (L pr) μ' ∧
      PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) none (L pr) μ' ∧
      BitInv Φ k a none none (L pr) μ' ∧
      (∀ x : ForallV, x ≠ mbm → x ≠ om → x ≠ pr → μ'.val (L x) = μ.val (L x)) ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV (.forallVar v s0 s1 body), u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) := by
  intro μ' lift L
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  have hmk : ∀ (a1 a2 a3 : ForallV),
      τ = L a1 → w = L a2 → μ.val (L a1) = L a1 → μ.val (L a2) = L a3 →
      (∀ x : ForallV, x ≠ a1 → x ≠ a2 → x ≠ a3 → μ'.val (L x) = μ.val (L x)) ∧
      (ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a (L a3) μ' ∧
       PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none (L a3) μ' ∧
       PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none (L a3) μ' ∧
       PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) none (L a3) μ' ∧
       PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) none (L a3) μ') ∧
      BitInv Φ k a none none (L a3) μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r))) := by
    intro a1 a2 a3 hτ hw h1s h23; subst hτ; subst hw
    have hfr : ∀ z : QBFV Φ k, z ≠ L a1 → z ≠ L a2 → z ≠ L a3 → μ'.val z = μ.val z :=
      fun z h1' h2' h3' => blockingMove_apply_other' μ h1s hne hneq h1' h2' (by rw [h23]; exact h3')
    have hfr_m : ∀ u : ModV (.forallVar v s0 s1 body), u ≠ .inl a1 → u ≠ .inl a2 → u ≠ .inl a3 → μ'.val (lift u) = μ.val (lift u) :=
      fun u h1' h2' h3' => hfr (lift u) (fun h => h1' (hinj h)) (fun h => h2' (hinj h)) (fun h => h3' (hinj h))
    exact ⟨fun x h1' h2' h3' => hfr_m (.inl x) (fun h => h1' (by cases h; rfl)) (fun h => h2' (by cases h; rfl)) (fun h => h3' (by cases h; rfl)),
      ⟨modQuietDiv_congr body (fun z => hfr_m (.inr (.inl z)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (modQuietDiv_change_τ body hqAll.1),
       portQuietDiv_congr (fun pv => hfr_m (.inr (.inr (0, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hqAll.2.1),
       portQuietDiv_congr (fun pv => hfr_m (.inr (.inr (1, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hqAll.2.2.1),
       portQuietDiv_congr (fun pv => hfr_m (.inr (.inr (2, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hqAll.2.2.2.1),
       portQuietDiv_congr (fun pv => hfr_m (.inr (.inr (3, pv))) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (portQuietDiv_change_τ hqAll.2.2.2.2)⟩,
      ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
      fun u hu => hfr _ (fun h => hu (.inl a1) (by injection h with h; injection h))
        (fun h => hu (.inl a2) (by injection h with h; injection h))
        (fun h => hu (.inl a3) (by injection h with h; injection h)),
      fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rcases hb with ⟨rfl, hmc, hde, hdi, hbe⟩ | ⟨rfl, hde, hmc, hdi, hbe⟩ |
                   ⟨rfl, hmbt, hmc, hde, hbe⟩ | ⟨rfl, hmbm, hmc, hde, hmbt⟩
    · -- B1: τ = L mc
      have hmem := h1.1; rw [E.hpref (.inl _)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      first
      | change (w = L (.p 1) ∨ w = L (.p 0)) ∨ w ∈ padBlock Φ k 0 at hmem
      | change (w = L (.p 3) ∨ w = L (.p 2)) ∨ w ∈ padBlock Φ k 0 at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · exfalso
        first
        | exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1 ++ [L (.m 1)] ++ padBlock Φ k 2 ++ [lift (.inr (.inr (2, .ent)))] ++ padBlock Φ k 3) (by rw [E.hpref (.inl (.p 1)), match_symm hom]; simp [modPref, L, lift, List.append_assoc]) h2
        | exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1 ++ [L (.m 3)] ++ padBlock Φ k 2 ++ [lift (.inr (.inr (3, .ent)))] ++ padBlock Φ k 3) (by rw [E.hpref (.inl (.p 3)), match_symm hom]; simp [modPref, L, lift, List.append_assoc]) h2
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := hmk _ _ .de rfl rfl hmc (match_symm hde)
        exact Or.inl ⟨L .de, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
          by rw [hfrL _ (by decide) (by decide) (by decide), hom], by rw [hfrL _ (by decide) (by decide) (by decide), hmbo], hq',
          Or.inr (Or.inl ⟨rfl, by dsimp only [L, lift]; rw [← match_symm hde]; exact blockingMove_apply_old μ hmc hne hneq (by rw [match_symm hde]; exact fun h => by cases hinj h),
            blockingMove_apply_left μ hne hneq,
            by rw [hfrL .di (by decide) (by decide) (by decide), hdi],
            by rw [hfrL .be (by decide) (by decide) (by decide), hbe]⟩)⟩⟩,
          hbit', fun x h1' h2' _ h4' _ _ _ _ _ => hfrL x h1' h2' h4', hfm, hfr⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- B2: τ = L .de
      have hmem := h1.1; rw [E.hpref (.inl .de)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((rfl | rfl) | hp0) | rfl) | hp1)
      · exfalso; exact not_swants_of_before hk (l1 := [L .ent] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
          (by rw [E.hpref (.inl (.p 0)), match_symm (by first | exact hmc | exact hpm_other.2 rfl)]; simp [modPref, L, lift, List.append_assoc]) h2
      · exfalso
        first
        | exact not_swants_of_before hk (l1 := [lift (.inr (.inr (2, .out)))] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1 ++ [L (.m 2)] ++ padBlock Φ k 2) (l3 := padBlock Φ k 3)
            (by rw [E.hpref (.inl (.p 2)), match_symm (hpm_other.1 rfl)]; simp [modPref, L, lift, List.append_assoc]) h2
        | exact not_swants_of_before hk (l1 := [lift (.inr (.inr (2, .out)))] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1) (l2 := padBlock Φ k 2) (l3 := padBlock Φ k 3)
            (by rw [E.hpref (.inl (.p 2)), match_symm hmc]; simp [modPref, L, lift, List.append_assoc]) h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := hmk .de .di .mbt rfl rfl hde hdi
        exact Or.inl ⟨L .mbt, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
          by rw [hfrL _ (by decide) (by decide) (by decide), hom], by rw [hfrL _ (by decide) (by decide) (by decide), hmbo], hq',
          Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [L, lift]; rw [← hdi]; exact blockingMove_apply_old μ hde hne hneq (by rw [hdi]; exact fun h => by cases hinj h),
            by rw [hfrL _ (by decide) (by decide) (by decide), hmc], blockingMove_apply_left μ hne hneq,
            by rw [hfrL .be (by decide) (by decide) (by decide), hbe]⟩))⟩⟩,
          hbit', fun x _ _ _ h4' h5' h6' _ _ _ => hfrL x h4' h5' h6', hfm, hfr⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · -- B3: τ = L .mbt
      have hmem := h1.1; rw [E.hpref (.inl .mbt)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := hmk .mbt .be _ rfl rfl hmbt hbe
        exact Or.inl ⟨L _, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
          by rw [hfrL _ (by decide) (by decide) (by decide), hom], by rw [hfrL _ (by decide) (by decide) (by decide), hmbo], hq',
          Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [L, lift]; rw [← hbe]; exact blockingMove_apply_old μ hmbt hne hneq (by rw [hbe]; exact fun h => by cases hinj h),
            by rw [hfrL _ (by decide) (by decide) (by decide), hmc],
            by rw [hfrL .de (by decide) (by decide) (by decide), hde], blockingMove_apply_left μ hne hneq⟩))⟩⟩,
          hbit', fun x _ _ _ _ _ h6' h7' h8' _ => hfrL x h6' h7' h8', hfm, hfr⟩
      · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [lift (.inr (.inl (ModV.ent body)))] ++ padBlock Φ k 2)
          (by rw [E.hpref (.inl .di), match_symm hde]; simp [modPref, L, lift, List.append_assoc]) h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- B4: τ = L mbm
      have hmem := h1.1; rw [E.hpref (.inl _)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := hmk _ _ _ rfl rfl hmbm hom
        exact Or.inr ⟨⟨by rw [hfrL .de (by decide) (by decide) (by decide), hde],
            by rw [hfrL .mbt (by decide) (by decide) (by decide), hmbt],
            by first | exact blockingMove_apply_left μ hne hneq | (rw [hfrL .mb0 (by decide) (by decide) (by decide)]; exact hmbo),
            by first | (rw [hfrL .mb1 (by decide) (by decide) (by decide)]; exact hmbo) | exact blockingMove_apply_left μ hne hneq⟩,
          by rw [hfrL _ (by decide) (by decide) (by decide), hmc],
          by dsimp only [L, lift]; rw [← hom]; exact blockingMove_apply_old μ hmbm hne hneq (by rw [hom]; exact fun h => by cases hinj h),
          hms, hav, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2, hbit', hfrL, hfm, hfr⟩
      · exfalso
        first
        | (refine not_swants_of_before hk (l1 := [lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1)
            (l3 := [L .mb1] ++ padBlock Φ k 2 ++ [lift (.inr (.inr (0, .ent))), lift (.inr (.inr (1, .ent)))] ++ padBlock Φ k 3) ?_ h2
           rw [E.hpref (.inl .be), match_symm hmbt]; simp [modPref, L, lift, List.append_assoc, List.cons_append]; done)
        | (refine not_swants_of_before hk (l1 := [lift (.inr (.inl (ModV.out body)))] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1 ++ [L .mb0])
            (l3 := padBlock Φ k 2 ++ [lift (.inr (.inr (0, .ent))), lift (.inr (.inr (1, .ent)))] ++ padBlock Φ k 3) ?_ h2
           rw [E.hpref (.inl .be), match_symm hmbt]; simp [modPref, L, lift, List.append_assoc, List.cons_append])
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
end Roommates.Convergence.ReachQBF
