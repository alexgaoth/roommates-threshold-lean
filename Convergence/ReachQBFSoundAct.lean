import Convergence.ReachQBFSound

/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Active-Module and Root Step Preservation (`modActive_step`, `root_step`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module proves single-step invariant preservation when the single vertex lies in an active
module or in the root (`modActive_step`, `root_step`), used in `Convergence.ReachQBFSoundEnd`
to establish `inv_step` and `reach_qbf_sound'`.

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

/-- Helper for `modActive_step`: `Noop` module. -/
private theorem modActive_step_noop {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {caller ret : QBFV Φ k} {emb : ModV (.noop : Prog Φ.qprefix.length) → ModV (compileProg Φ)}
    (E : ModEmb Φ k .noop caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hma : ModActive Φ k .noop caller ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ) :
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    br = none ∧ τ = lift (ModV.out .noop) ∧ w = ret ∧ μ.val (lift (ModV.out .noop)) = lift (ModV.out .noop) ∧
      (∀ μ₁ : Matching (QBFV Φ k), μ₁.val (lift (ModV.out .noop)) = ret →
        (∀ u, u ≠ ModV.out .noop → μ₁.val (lift u) = μ.val (lift u)) →
        ModReturned Φ k .noop caller ret lift a_in a μ₁) := by
  rcases hma with ⟨_, rfl, rfl, hent, rfl, hout⟩
  have hmem := h1.1; rw [E.hpref NoopV.out] at hmem
  simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((rfl | hp0) | rfl) | hp1)
  · exfalso; exact not_swants_of_first hk
      (tl := padBlock Φ k 0 ++ [.inl (.mod (emb NoopV.out))] ++ padBlock Φ k 1)
      (by rw [E.hpref NoopV.ent, hent]; simp [modPref, List.append_assoc]) h2
  · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  · exact ⟨rfl, rfl, rfl, hout, fun μ₁ h1' h2' =>
      ⟨rfl, by rw [h2' NoopV.ent (by intro h; cases h), hent], h1'⟩⟩
  · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2

/-- Helper for `modActive_step`: `Fail` module. -/
private theorem modActive_step_fail {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {caller ret : QBFV Φ k} {emb : ModV (.fail : Prog Φ.qprefix.length) → ModV (compileProg Φ)}
    (E : ModEmb Φ k .fail caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hma : ModActive Φ k .fail caller ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    ∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      ModActive Φ k .fail caller ret lift none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV (.fail : Prog Φ.qprefix.length), u ≠ emb z) →
        μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r))) := by
  intro μ' lift
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hma with ⟨_, rfl, hent, hom, ⟨rfl, hinp, hsr⟩ | hsc⟩
  · have hmem := h1.1; rw [E.hpref FailV.inp] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [lift FailV.inp] ++ padBlock Φ k 1)
        (by rw [E.hpref FailV.ent, hent]; simp [modPref, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ lift FailV.inp → z ≠ lift (FailV.sink .d) →
          z ≠ lift (FailV.sink .a) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hinp hne hneq h1' h2' (by rw [hsr.1]; exact h3')
      have hda : μ.val (lift (FailV.sink .d)) = lift (FailV.sink .a) := hsr.1
      refine ⟨none, lift (FailV.sink .a),
        ⟨rfl, rfl,
          by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
          by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hom],
          Or.inr ⟨blockingMove_apply_right μ hne hneq, Or.inl ⟨rfl,
            by
              change μ'.val (lift (FailV.sink .a)) = lift (FailV.sink .a)
              rw [← hda]
              exact blockingMove_apply_old μ hinp hne hneq (by rw [hda]; exact fun h => by cases hinj h),
            by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hsr.2]⟩⟩⟩,
        ⟨fun _ => rfl, fun v idx => by
          rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu FailV.inp (by injection h with h; injection h))
          (fun h => hu (FailV.sink .d) (by injection h with h; injection h))
          (fun h => hu (FailV.sink .a) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · have hτ : μ.val τ = τ := by rcases hsc.2 with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> exact h
    obtain ⟨τ', hsc', hfr⟩ := sinkCyc_step hk (fun s1 s2 h => by have := hinj h; cases this; rfl)
      (fun s => E.hpref (FailV.sink s)) hpad hsc hτ hne hneq h1 h2
    refine ⟨none, τ',
      ⟨rfl, rfl,
        by rw [hfr _ (fun s h => by cases hinj h), hent],
        by rw [hfr _ (fun s h => by cases hinj h), hom],
        Or.inr hsc'⟩,
      ⟨fun _ => rfl, fun v idx => by rw [hfr _ (fun _ h => by cases h)]; exact hbit.2 v idx⟩,
      fun u hu => hfr _ (fun s h => hu (FailV.sink s) (by injection h with h; injection h)),
      fun r => hfr _ (fun _ h => by cases h)⟩

private def ModActiveStepRes {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (emb : ModV M → ModV (compileProg Φ))
    (a_in a : Fin Φ.qprefix.length → Bool) (br : Option (BitReq Φ))
    (τ w : QBFV Φ k) (μ : Matching (QBFV Φ k)) (hne : τ ≠ w) (hneq : μ.val τ ≠ w) : Prop :=
  let μ' := blockingMove μ hne hneq
  let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
  (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
    ModActive Φ k M caller ret lift none a_in a br' τ' μ' ∧
    BitInv Φ k a br' none τ' μ' ∧
    (∀ u : ModV (compileProg Φ), (∀ z : ModV M, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
    (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
  (br = none ∧ τ = lift (ModV.out M) ∧ w = ret ∧ μ.val (lift (ModV.out M)) = lift (ModV.out M) ∧
    (∀ μ₁ : Matching (QBFV Φ k), μ₁.val (lift (ModV.out M)) = ret →
      (∀ u, u ≠ ModV.out M → μ₁.val (lift u) = μ.val (lift u)) →
      ModReturned Φ k M caller ret lift a_in a μ₁))

private def ModActiveStepHyp {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length) : Prop :=
  ∀ {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)},
    ModEmb Φ k M caller ret emb →
    ∀ {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)},
      (∀ req, br = some req → req.mode = .both) →
      ∀ {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)},
        IsAcceptable (qbfGraph Φ hk) μ → PadsPaired Φ k μ →
        ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ →
        BitInv Φ k a br none τ μ →
        μ.val w ≠ w → SWants Φ hk μ τ w → SWants Φ hk μ w τ →
        ∀ (hne : τ ≠ w) (hneq : μ.val τ ≠ w),
          ModActiveStepRes M caller ret emb a_in a br τ w μ hne hneq

/-- Helper for `modActive_step`: `Seq2` phases 1–4. -/
private theorem modActive_step_seq2_part1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length} (ih0 : ModActiveStepHyp hk m0)
    {caller ret : QBFV Φ k} {emb : ModV (.seq2 m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.seq2 m0 m1) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller)
    (hph :
      let L (s : SeqV) : QBFV Φ k := .inl (.mod (emb (.inl s)))
      let L0 := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let L1 := fun z => (.inl (.mod (emb (.inr (.inr z)))) : QBFV Φ k)
      let e0 := L0 (ModV.ent m0); let o0 := L0 (ModV.out m0)
      (br = none ∧ a = a_in ∧ τ = L .p0 ∧ μ.val (L .p0) = L .p0 ∧
          μ.val (L .m0) = L .p1 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (μ.val (L .p0) = e0 ∧ μ.val (L .m0) = L .p1 ∧ μ.val (L .m1) = L .p2 ∧
          ModActive Φ k m0 (L .p0) (L .p1) L0 none a_in a br τ μ ∧
          ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (br = none ∧ τ = L .m0 ∧ μ.val (L .m0) = L .m0 ∧
          μ.val (L .p0) = e0 ∧ μ.val (L .p1) = o0 ∧ μ.val (L .m1) = L .p2 ∧
          ModReturned Φ k m0 (L .p0) (L .p1) L0 a_in a μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = o0 ∧ μ.val (L .m1) = L .p2 ∧
          ModUnwind Φ k m0 (L .p1) L0 none a_in a br τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.seq2 m0 m1) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.seq2 m0 m1) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : SeqV → QBFV Φ k := fun s => lift (.inl s)
  set L0 : ModV m0 → QBFV Φ k := fun z => lift (.inr (.inl z))
  set L1 : ModV m1 → QBFV Φ k := fun z => lift (.inr (.inr z))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, rfl, rfl, hp0, hm0, hm1, hq0, hq1⟩ |
    ⟨hp0, hm0, hm1, hma0, hq1⟩ |
    ⟨rfl, rfl, hm0, hp0, hp1, hm1, hret0, hq1⟩ |
    ⟨hm0, hp1, hm1, hmu0, hq1⟩
  · -- Phase 1: τ = L .p0
    have hmem := h1.1; rw [E.hpref (.inl .p0)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0') | rfl) | hp1') | rfl) | hp2')
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .p0] ++ padBlock Φ k 1)
        (by rw [E.hpref (.inl .ent), hent]; simp [modPref, L, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_first hk (tl := [L .p0] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .m0), hm0]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · obtain ⟨hma0', hfr⟩ := modQuiet_enter m0 (caller := L .p0) (ret := L .p1)
        (fun u1 u2 h => by have := hinj h; cases this; rfl)
        (fun u h => by cases hinj h) hq0 hp0 hne hneq
      exact Or.inl ⟨none, μ.val (L0 (ModV.ent m0)),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hent],
         Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm0],
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm1],
           hma0',
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun z h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .p0) (by injection h with h; injection h))
          (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
  · -- Phase 2: ModActive m0
    rcases ih0 (modEmb_seq0 E) hbr_nb hacc hpad hma0 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hma0', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, ho0, hmk⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hp0],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm0],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm1],
           hma0',
           modQuietDiv_congr m1 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · have hp1_m0 : μ.val (L .p1) = L .m0 := match_symm hm0
      have hfr : ∀ z : QBFV Φ k, z ≠ L0 (ModV.out m0) → z ≠ L .p1 → z ≠ L .m0 → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ ho0 hne hneq h1' h2' (by rw [hp1_m0]; exact h3')
      exact Or.inl ⟨none, L .m0,
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
           by change μ'.val (L .m0) = L .m0; rw [← hp1_m0]; exact blockingMove_apply_old μ ho0 hne hneq (by rw [hp1_m0]; exact fun h => by cases hinj h),
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hp0],
           blockingMove_apply_right μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hm1],
           hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _
             (fun h => hu (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h) (fun h => by cases hinj h)),
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inl (ModV.out m0))) (by injection h with h; injection h))
          (fun h => hu (.inl .p1) (by injection h with h; injection h))
          (fun h => hu (.inl .m0) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- Phase 3: τ = L .m0
    have hmem := h1.1; rw [E.hpref (.inl .m0)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1 ++ [L .m1] ++ padBlock Φ k 2 ++ [L1 (ModV.ent m1)] ++ padBlock Φ k 3)
        (by rw [E.hpref (.inl .p1), hp1]; simp [modPref, L, L0, L1, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L .m0 → z ≠ L .p0 → z ≠ L0 (ModV.ent m0) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm0 hne hneq h1' h2' (by rw [hp0]; exact h3')
      have he0_sing : μ'.val (L0 (ModV.ent m0)) = L0 (ModV.ent m0) := by
        have h : μ.val (L .p0) = L0 (ModV.ent m0) := hp0
        rw [← h]; exact blockingMove_apply_old μ hm0 hne hneq (by rw [h]; exact fun h => by cases hinj h)
      exact Or.inl ⟨none, L0 (ModV.ent m0),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hp1],
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hm1],
           modReturned_startUnwind m0 hret0 he0_sing (fun u hu => hfr _ (fun h => by cases hinj h)
             (fun h => by cases hinj h) (fun h => hu (by have := hinj h; cases this; rfl))),
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .m0) (by injection h with h; injection h))
          (fun h => hu (.inl .p0) (by injection h with h; injection h))
          (fun h => hu (.inr (.inl (ModV.ent m0))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- Phase 4: ModUnwind m0
    rcases modUnwind_step hk m0 (modEmb_seq0 E) hbr_nb hacc hpad hmu0 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmu0', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms0, hq0', hp1_sing, hbit', hfr_z⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm0],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hp1],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm1],
           hmu0',
           modQuietDiv_congr m1 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .ent] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
        (by rw [E.hpref (.inl .p0), match_symm hm0]; simp [modPref, L, lift, List.append_assoc]) h2
    · exact Or.inl ⟨none, L .p1,
        ⟨by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hms0, rfl, hp1_sing,
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hm0],
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hm1],
           hq0',
           modQuietDiv_congr m1 (fun u => hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩))))⟩,
        hbit',
        fun u hu => hfr_z _ (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h))
          (fun h => hu (.inl .p1) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩

/-- Helper for `modActive_step`: `Seq2` phases 5–8. -/
private theorem modActive_step_seq2_part2 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length} (ih1 : ModActiveStepHyp hk m1)
    {caller ret : QBFV Φ k} {emb : ModV (.seq2 m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.seq2 m0 m1) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller)
    (hph :
      let L (s : SeqV) : QBFV Φ k := .inl (.mod (emb (.inl s)))
      let L0 := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let L1 := fun z => (.inl (.mod (emb (.inr (.inr z)))) : QBFV Φ k)
      let e1 := L1 (ModV.ent m1); let o1 := L1 (ModV.out m1)
      (br = none ∧ ModSound m0 a_in a ∧ τ = L .p1 ∧ μ.val (L .p1) = L .p1 ∧
          μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = e1 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModActive Φ k m1 (L .p1) (L .p2) L1 none a1 a br τ μ) ∨
      (br = none ∧ τ = L .m1 ∧ μ.val (L .m1) = L .m1 ∧
          μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = e1 ∧ μ.val (L .p2) = o1 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModReturned Φ k m1 (L .p1) (L .p2) L1 a1 a μ) ∨
      (μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p1 ∧ μ.val (L .p2) = o1 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModUnwind Φ k m1 (L .p2) L1 none a1 a br τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.seq2 m0 m1) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.seq2 m0 m1) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : SeqV → QBFV Φ k := fun s => lift (.inl s)
  set L0 : ModV m0 → QBFV Φ k := fun z => lift (.inr (.inl z))
  set L1 : ModV m1 → QBFV Φ k := fun z => lift (.inr (.inr z))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, hms0, rfl, hp1, hm0, hm1, hq0, hq1⟩ |
    ⟨hm0, hp1, hm1, hq0, a1, hms0, hma1⟩ |
    ⟨rfl, rfl, hm1, hm0, hp1, hp2, hq0, a1, hms0, hret1⟩ |
    ⟨hm0, hm1, hp2, hq0, a1, hms0, hmu1⟩
  · -- Phase 5: τ = L .p1
    have hmem := h1.1; rw [E.hpref (.inl .p1)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((((rfl | hp0') | rfl) | hp1') | rfl) | hp2') | rfl) | hp3')
    · exfalso; exact modQuiet_out_not_swants_ret hk m0 (modEmb_seq0 E) hq0 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl .m0)]; simp [modPref, L, lift]) hm0 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exfalso; exact not_swants_of_first hk (tl := [L .p1] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .m1), hm1]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
    · obtain ⟨hma1', hfr⟩ := modQuiet_enter m1 (caller := L .p1) (ret := L .p2)
        (fun u1 u2 h => by have := hinj h; cases this; rfl)
        (fun u h => by cases hinj h) hq1 hp1 hne hneq
      exact Or.inl ⟨none, μ.val (L1 (ModV.ent m1)),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm0],
           blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm1],
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun z h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0),
           a, hms0, hma1'⟩)))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .p1) (by injection h with h; injection h))
          (fun z h => hu (.inr (.inr z)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 3 hp3' h2
  · -- Phase 6: ModActive m1
    rcases ih1 (modEmb_seq1 E) hbr_nb hacc hpad hma1 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hma1', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, ho1, hmk⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm0],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hp1],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm1],
           modQuietDiv_congr m0 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m0 hq0),
           a1, hms0, hma1'⟩)))))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inr z))), hfr_root⟩
    · have hp2_m1 : μ.val (L .p2) = L .m1 := match_symm hm1
      have hfr : ∀ z : QBFV Φ k, z ≠ L1 (ModV.out m1) → z ≠ L .p2 → z ≠ L .m1 → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ ho1 hne hneq h1' h2' (by rw [hp2_m1]; exact h3')
      exact Or.inl ⟨none, L .m1,
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
           by change μ'.val (L .m1) = L .m1; rw [← hp2_m1]; exact blockingMove_apply_old μ ho1 hne hneq (by rw [hp2_m1]; exact fun h => by cases hinj h),
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hm0],
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hp1],
           blockingMove_apply_right μ hne hneq,
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0),
           a1, hms0, hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _
             (fun h => hu (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h) (fun h => by cases hinj h))⟩))))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inr (ModV.out m1))) (by injection h with h; injection h))
          (fun h => hu (.inl .p2) (by injection h with h; injection h))
          (fun h => hu (.inl .m1) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- Phase 7: τ = L .m1
    have hmem := h1.1; rw [E.hpref (.inl .m1)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L .m1] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        (by rw [E.hpref (.inl .p2), hp2]; simp [modPref, L, L1, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L .m1 → z ≠ L .p1 → z ≠ L1 (ModV.ent m1) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm1 hne hneq h1' h2' (by rw [hp1]; exact h3')
      have he1_sing : μ'.val (L1 (ModV.ent m1)) = L1 (ModV.ent m1) := by
        have h : μ.val (L .p1) = L1 (ModV.ent m1) := hp1
        rw [← h]; exact blockingMove_apply_old μ hm1 hne hneq (by rw [h]; exact fun h => by cases hinj h)
      exact Or.inl ⟨none, L1 (ModV.ent m1),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hm0],
           blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hp2],
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0),
           a1, hms0, modReturned_startUnwind m1 hret1 he1_sing (fun u hu => hfr _ (fun h => by cases hinj h)
             (fun h => by cases hinj h) (fun h => hu (by have := hinj h; cases this; rfl)))⟩)))))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .m1) (by injection h with h; injection h))
          (fun h => hu (.inl .p1) (by injection h with h; injection h))
          (fun h => hu (.inr (.inr (ModV.ent m1))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- Phase 8: ModUnwind m1
    rcases modUnwind_step hk m1 (modEmb_seq1 E) hbr_nb hacc hpad hmu1 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmu1', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms1, hq1', hp2_sing, hbit', hfr_z⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm0],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm1],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hp2],
           modQuietDiv_congr m0 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m0 hq0),
           a1, hms0, hmu1'⟩)))))))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inr z))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L0 (ModV.out m0)] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1)
        (l2 := padBlock Φ k 2) (l3 := padBlock Φ k 3)
        (by rw [E.hpref (.inl .p1), match_symm hm1]; simp [modPref, L, L0, lift, List.append_assoc]) h2
    · exact Or.inl ⟨none, L .p2,
        ⟨by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ⟨a1, hms0, hms1⟩, rfl, hp2_sing,
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hm0],
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hm1],
           modQuietDiv_congr m0 (fun u => hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0),
           hq1'⟩)))))))⟩,
        hbit',
        fun u hu => hfr_z _ (fun z h => hu (.inr (.inr z)) (by injection h with h; injection h))
          (fun h => hu (.inl .p2) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩

/-- Helper for `modActive_step`: `Seq2` phase 9 (`τ = L .p2`). -/
private theorem modActive_step_seq2_part3 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.seq2 m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.seq2 m0 m1) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)} (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller)
    (hph :
      let L (s : SeqV) : QBFV Φ k := .inl (.mod (emb (.inl s)))
      let L0 := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let L1 := fun z => (.inl (.mod (emb (.inr (.inr z)))) : QBFV Φ k)
      br = none ∧ ModSound (.seq2 m0 m1) a_in a ∧ τ = L .p2 ∧
        μ.val (L .p2) = L .p2 ∧ μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p1 ∧
        ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.seq2 m0 m1) caller ret emb a_in a br τ w μ hne hneq := by
  set lift : ModV (.seq2 m0 m1) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : SeqV → QBFV Φ k := fun s => lift (.inl s)
  rcases hph with ⟨rfl, hms, rfl, hp2, hm0, hm1, hq0, hq1⟩
  have hmem := h1.1; rw [E.hpref (.inl .p2)] at hmem
  simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((((rfl | hp0') | rfl) | hp1') | rfl) | hp2')
  · exfalso; exact modQuiet_out_not_swants_ret hk m1 (modEmb_seq1 E) hq1 h2
  · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
      (by rw [E.hpref (.inl .m1)]; simp [modPref, L, lift]) hm1 h2
  · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
  · exact Or.inr ⟨rfl, rfl, rfl, hp2, fun μ₁ h1' h2' =>
      ⟨hms, by rw [h2' (.inl .ent) (by intro h; cases h), hent], h1',
       by rw [h2' (.inl .m0) (by intro h; cases h), hm0],
       by rw [h2' (.inl .m1) (by intro h; cases h), hm1],
       modQuietDiv_congr m0 (fun z => h2' (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
       modQuietDiv_congr m1 (fun z => h2' (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩⟩
  · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2

/-- Helper for `modActive_step`: `Choice` phases 1–4. -/
private theorem modActive_step_choice_part1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length} (ih0 : ModActiveStepHyp hk m0)
    {caller ret : QBFV Φ k} {emb : ModV (.choice m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.choice m0 m1) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller)
    (hph :
      let L (c : ChoiceV) : QBFV Φ k := .inl (.mod (emb (.inl c)))
      let L0 := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let L1 := fun z => (.inl (.mod (emb (.inr (.inr z)))) : QBFV Φ k)
      let e0 := L0 (ModV.ent m0); let o0 := L0 (ModV.out m0)
      (br = none ∧ a = a_in ∧ τ = L .inp ∧ μ.val (L .inp) = L .inp ∧
          μ.val (L .m) = L .out ∧ ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (μ.val (L .inp) = e0 ∧ μ.val (L .m) = L .out ∧
          ModActive Φ k m0 (L .inp) (L .out) L0 none a_in a br τ μ ∧
          ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (br = none ∧ τ = L .m ∧ μ.val (L .m) = L .m ∧
          μ.val (L .inp) = e0 ∧ μ.val (L .out) = o0 ∧
          ModReturned Φ k m0 (L .inp) (L .out) L0 a_in a μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
      (μ.val (L .inp) = L .m ∧ μ.val (L .out) = o0 ∧
          ModUnwind Φ k m0 (L .out) L0 none a_in a br τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.choice m0 m1) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.choice m0 m1) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ChoiceV → QBFV Φ k := fun c => lift (.inl c)
  set L0 : ModV m0 → QBFV Φ k := fun z => lift (.inr (.inl z))
  set L1 : ModV m1 → QBFV Φ k := fun z => lift (.inr (.inr z))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, rfl, rfl, hinp, hm, hq0, hq1⟩ |
    ⟨hinp, hm, hma0, hq1⟩ |
    ⟨rfl, rfl, hm, hinp, hout, hret0, hq1⟩ |
    ⟨hinp, hout, hmu0, hq1⟩
  · -- Phase 1: τ = L .inp
    have hmem := h1.1; rw [E.hpref (.inl .inp)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0') | rfl) | hp1') | (rfl | rfl)) | hp2')
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .inp] ++ padBlock Φ k 1)
        (by rw [E.hpref (.inl .ent), hent]; simp [modPref, L, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_first hk (tl := [L .inp] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .m), hm]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · obtain ⟨hma0', hfr⟩ := modQuiet_enter m0 (caller := L .inp) (ret := L .out)
        (fun u1 u2 h => by have := hinj h; cases this; rfl)
        (fun u h => by cases hinj h) hq0 hinp hne hneq
      exact Or.inl ⟨none, μ.val (L0 (ModV.ent m0)),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hent],
         Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm],
           hma0',
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun z h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .inp) (by injection h with h; injection h))
          (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · obtain ⟨hma1', hfr⟩ := modQuiet_enter m1 (caller := L .inp) (ret := L .out)
        (fun u1 u2 h => by have := hinj h; cases this; rfl)
        (fun u h => by cases hinj h) hq1 hinp hne hneq
      exact Or.inl ⟨none, μ.val (L1 (ModV.ent m1)),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun u h => by cases hinj h), hm],
           hma1',
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun z h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0)⟩))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .inp) (by injection h with h; injection h))
          (fun z h => hu (.inr (.inr z)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
  · -- Phase 2: ModActive m0
    rcases ih0 (modEmb_choice0 E) hbr_nb hacc hpad hma0 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hma0', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, ho0, hmk⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hinp],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm],
           hma0',
           modQuietDiv_congr m1 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · have hout_m : μ.val (L .out) = L .m := match_symm hm
      have hfr : ∀ z : QBFV Φ k, z ≠ L0 (ModV.out m0) → z ≠ L .out → z ≠ L .m → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ ho0 hne hneq h1' h2' (by rw [hout_m]; exact h3')
      exact Or.inl ⟨none, L .m,
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
           by change μ'.val (L .m) = L .m; rw [← hout_m]; exact blockingMove_apply_old μ ho0 hne hneq (by rw [hout_m]; exact fun h => by cases hinj h),
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hinp],
           blockingMove_apply_right μ hne hneq,
           hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _
             (fun h => hu (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h) (fun h => by cases hinj h)),
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inl (ModV.out m0))) (by injection h with h; injection h))
          (fun h => hu (.inl .out) (by injection h with h; injection h))
          (fun h => hu (.inl .m) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- Phase 3: τ = L .m (m0 Returned)
    have hmem := h1.1; rw [E.hpref (.inl .m)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_first hk
        (tl := [L1 (ModV.out m1)] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        (by rw [E.hpref (.inl .out), hout]; simp [modPref, L, L0, L1, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L .m → z ≠ L .inp → z ≠ L0 (ModV.ent m0) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm hne hneq h1' h2' (by rw [hinp]; exact h3')
      have he0_sing : μ'.val (L0 (ModV.ent m0)) = L0 (ModV.ent m0) := by
        have h : μ.val (L .inp) = L0 (ModV.ent m0) := hinp
        rw [← h]; exact blockingMove_apply_old μ hm hne hneq (by rw [h]; exact fun h => by cases hinj h)
      exact Or.inl ⟨none, L0 (ModV.ent m0),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_right μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hout],
           modReturned_startUnwind m0 hret0 he0_sing (fun u hu => hfr _ (fun h => by cases hinj h)
             (fun h => by cases hinj h) (fun h => hu (by have := hinj h; cases this; rfl))),
           modQuietDiv_congr m1 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .m) (by injection h with h; injection h))
          (fun h => hu (.inl .inp) (by injection h with h; injection h))
          (fun h => hu (.inr (.inl (ModV.ent m0))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- Phase 4: ModUnwind m0
    rcases modUnwind_step hk m0 (modEmb_choice0 E) hbr_nb hacc hpad hmu0 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmu0', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms0, hq0', hout_sing, hbit', hfr_z⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hinp],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hout],
           hmu0',
           modQuietDiv_congr m1 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩)))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .ent] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := [L1 (ModV.ent m1)] ++ padBlock Φ k 2)
        (by rw [E.hpref (.inl .inp), hinp]; simp [modPref, L, L1, lift, List.append_assoc]) h2
    · exact Or.inl ⟨none, L .out,
        ⟨by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl hms0, rfl, hout_sing,
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hinp],
           hq0',
           modQuietDiv_congr m1 (fun u => hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m1 hq1)⟩))))))⟩,
        hbit',
        fun u hu => hfr_z _ (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h))
          (fun h => hu (.inl .out) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩

/-- Helper for `modActive_step`: `Choice` phases 5–8. -/
private theorem modActive_step_choice_part2 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {m0 m1 : Prog Φ.qprefix.length} (ih1 : ModActiveStepHyp hk m1)
    {caller ret : QBFV Φ k} {emb : ModV (.choice m0 m1) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.choice m0 m1) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller)
    (hph :
      let L (c : ChoiceV) : QBFV Φ k := .inl (.mod (emb (.inl c)))
      let L0 := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let L1 := fun z => (.inl (.mod (emb (.inr (.inr z)))) : QBFV Φ k)
      let e1 := L1 (ModV.ent m1); let o1 := L1 (ModV.out m1)
      (μ.val (L .inp) = e1 ∧ μ.val (L .m) = L .out ∧
          ModActive Φ k m1 (L .inp) (L .out) L1 none a_in a br τ μ ∧
          ModQuietDiv Φ k m0 L0 none a τ μ) ∨
      (br = none ∧ τ = L .m ∧ μ.val (L .m) = L .m ∧
          μ.val (L .inp) = e1 ∧ μ.val (L .out) = o1 ∧
          ModReturned Φ k m1 (L .inp) (L .out) L1 a_in a μ ∧ ModQuietDiv Φ k m0 L0 none a τ μ) ∨
      (μ.val (L .inp) = L .m ∧ μ.val (L .out) = o1 ∧
          ModUnwind Φ k m1 (L .out) L1 none a_in a br τ μ ∧ ModQuietDiv Φ k m0 L0 none a τ μ) ∨
      (br = none ∧ ModSound (.choice m0 m1) a_in a ∧ τ = L .out ∧
          μ.val (L .out) = L .out ∧ μ.val (L .inp) = L .m ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.choice m0 m1) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.choice m0 m1) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ChoiceV → QBFV Φ k := fun c => lift (.inl c)
  set L0 : ModV m0 → QBFV Φ k := fun z => lift (.inr (.inl z))
  set L1 : ModV m1 → QBFV Φ k := fun z => lift (.inr (.inr z))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨hinp, hm, hma1, hq0⟩ |
    ⟨rfl, rfl, hm, hinp, hout, hret1, hq0⟩ |
    ⟨hinp, hout, hmu1, hq0⟩ |
    ⟨rfl, hms, rfl, hout, hinp, hq0, hq1⟩
  · -- Phase 5: ModActive m1
    rcases ih1 (modEmb_choice1 E) hbr_nb hacc hpad hma1 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hma1', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, ho1, hmk⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hinp],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hm],
           hma1',
           modQuietDiv_congr m0 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m0 hq0)⟩))))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inr z))), hfr_root⟩
    · have hout_m : μ.val (L .out) = L .m := match_symm hm
      have hfr : ∀ z : QBFV Φ k, z ≠ L1 (ModV.out m1) → z ≠ L .out → z ≠ L .m → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ ho1 hne hneq h1' h2' (by rw [hout_m]; exact h3')
      exact Or.inl ⟨none, L .m,
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
           by change μ'.val (L .m) = L .m; rw [← hout_m]; exact blockingMove_apply_old μ ho1 hne hneq (by rw [hout_m]; exact fun h => by cases hinj h),
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hinp],
           blockingMove_apply_right μ hne hneq,
           hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _
             (fun h => hu (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h) (fun h => by cases hinj h)),
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0)⟩)))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inr (ModV.out m1))) (by injection h with h; injection h))
          (fun h => hu (.inl .out) (by injection h with h; injection h))
          (fun h => hu (.inl .m) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- Phase 6: τ = L .m (m1 Returned)
    have hmem := h1.1; rw [E.hpref (.inl .m)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_before hk
        (l1 := [L0 (ModV.out m0)]) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        (by rw [E.hpref (.inl .out), hout]; simp [modPref, L, L0, L1, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L .m → z ≠ L .inp → z ≠ L1 (ModV.ent m1) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm hne hneq h1' h2' (by rw [hinp]; exact h3')
      have he1_sing : μ'.val (L1 (ModV.ent m1)) = L1 (ModV.ent m1) := by
        have h : μ.val (L .inp) = L1 (ModV.ent m1) := hinp
        rw [← h]; exact blockingMove_apply_old μ hm hne hneq (by rw [h]; exact fun h => by cases hinj h)
      exact Or.inl ⟨none, L1 (ModV.ent m1),
        ⟨by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_right μ hne hneq,
           by rw [hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h), hout],
           modReturned_startUnwind m1 hret1 he1_sing (fun u hu => hfr _ (fun h => by cases hinj h)
             (fun h => by cases hinj h) (fun h => hu (by have := hinj h; cases this; rfl))),
           modQuietDiv_congr m0 (fun u => hfr _ (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0)⟩))))))⟩,
        ⟨fun _ => rfl, fun v idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl .m) (by injection h with h; injection h))
          (fun h => hu (.inl .inp) (by injection h with h; injection h))
          (fun h => hu (.inr (.inr (ModV.ent m1))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- Phase 7: ModUnwind m1
    rcases modUnwind_step hk m1 (modEmb_choice1 E) hbr_nb hacc hpad hmu1 hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmu1', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms1, hq1', hout_sing, hbit', hfr_z⟩
    · exact Or.inl ⟨br', τ',
        ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_mod _ (fun z h => by cases E.hinj h), hinp],
           by rw [hfr_mod _ (fun z h => by cases E.hinj h), hout],
           hmu1',
           modQuietDiv_congr m0 (fun u => hfr_mod _ (fun z h => by cases E.hinj h))
             (modQuietDiv_change_τ m0 hq0)⟩))))))⟩,
        hbit',
        fun u hu => hfr_mod u (fun z => hu (.inr (.inr z))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .ent] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1 ++ [L0 (ModV.ent m0)]) (l3 := padBlock Φ k 2)
        (by rw [E.hpref (.inl .inp), hinp]; simp [modPref, L, L0, lift, List.append_assoc]) h2
    · exact Or.inl ⟨none, L .out,
        ⟨by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hent],
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr hms1, rfl, hout_sing,
           by rw [hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h), hinp],
           modQuietDiv_congr m0 (fun u => hfr_z _ (fun z h => by cases hinj h) (fun h => by cases hinj h))
             (modQuietDiv_change_τ m0 hq0),
           hq1'⟩))))))⟩,
        hbit',
        fun u hu => hfr_z _ (fun z h => hu (.inr (.inr z)) (by injection h with h; injection h))
          (fun h => hu (.inl .out) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩
  · -- Phase 8: τ = L .out
    have hmem := h1.1; rw [E.hpref (.inl .out)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | rfl) | hp0') | rfl) | hp1') | rfl) | hp2'
    · exfalso; exact modQuiet_out_not_swants_ret hk m0 (modEmb_choice0 E) hq0 h2
    · exfalso; exact modQuiet_out_not_swants_ret hk m1 (modEmb_choice1 E) hq1 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl .m)]; simp [modPref, L, lift]) (match_symm hinp) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exact Or.inr ⟨rfl, rfl, rfl, hout, fun μ₁ h1' h2' =>
        ⟨hms, by rw [h2' (.inl .ent) (by intro h; cases h), hent], h1',
         by rw [h2' (.inl .inp) (by intro h; cases h), hinp],
         modQuietDiv_congr m0 (fun z => h2' (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ m0 hq0),
         modQuietDiv_congr m1 (fun z => h2' (.inr (.inr z)) (by intro h; cases h)) (modQuietDiv_change_τ m1 hq1)⟩⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2

private def ForallDispCfg (val : Bool) (pc mc pr mbm om mbo oo : ForallV)
    (im io : Fin 4) (kmain kother : PortKind) (smain sother s0 s1 : ℕ) : Prop :=
  (val = false ∧ pc = .p 0 ∧ mc = .m 0 ∧ pr = .p 1 ∧ mbm = .mb0 ∧ om = .o0 ∧
    mbo = .mb1 ∧ oo = .o1 ∧ im = 0 ∧ io = 1 ∧ kmain = .r0 ∧ kother = .r1 ∧ smain = s0 ∧ sother = s1) ∨
  (val = true ∧ pc = .p 2 ∧ mc = .m 2 ∧ pr = .p 3 ∧ mbm = .mb1 ∧ om = .o1 ∧
    mbo = .mb0 ∧ oo = .o0 ∧ im = 1 ∧ io = 0 ∧ kmain = .r1 ∧ kother = .r0 ∧ smain = s1 ∧ sother = s0)

private def ForallDispStepRes {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} (emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ))
    (val : Bool) (pc mc pr mbm om mbo oo : ForallV)
    (im io : Fin 4) (kmain kother : PortKind) (smain sother : ℕ)
    (a_stage a : Fin Φ.qprefix.length → Bool) (τ w : QBFV Φ k) (μ : Matching (QBFV Φ k))
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) : Prop :=
  let μ' := blockingMove μ hne hneq
  let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
  let L := fun f => lift (.inl f)
  (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
    ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo im io kmain kother smain sother
      none a_stage a br' τ' μ' (ModActive Φ k body (L .di) (L .be) (fun z => lift (.inr (.inl z))) none a_stage a br' τ' μ') ∧
    BitInv Φ k a br' none τ' μ' ∧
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
    (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r))))

/-- Shared frame helper when a `ForallV` control move replaces `(a2, a3)` with `(a1, a2)`. -/
private theorem forallDispStage_mk {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {a : Fin Φ.qprefix.length → Bool} {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hqAll : ModQuietDiv Φ k body (fun z => .inl (.mod (emb (.inr (.inl z))))) none a τ μ ∧
      PortQuietDiv Φ k v .r0 s0 (fun pv => .inl (.mod (emb (.inr (.inr (0, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .r1 s1 (fun pv => .inl (.mod (emb (.inr (.inr (1, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .f01 0 (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) none τ μ ∧
      PortQuietDiv Φ k v .f10 0 (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) none τ μ)
    (hbit : BitInv Φ k a none none τ μ) (hne : τ ≠ w) (hneq : μ.val τ ≠ w)
    (a1 a2 a3 : ForallV)
    (hτ : τ = .inl (.mod (emb (.inl a1)))) (hw : w = .inl (.mod (emb (.inl a2))))
    (h1s : μ.val (.inl (.mod (emb (.inl a1)))) = .inl (.mod (emb (.inl a1))))
    (h23 : μ.val (.inl (.mod (emb (.inl a2)))) = .inl (.mod (emb (.inl a3)))) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    let L := fun f => lift (.inl f)
    (∀ x : ForallV, x ≠ a1 → x ≠ a2 → x ≠ a3 → μ'.val (L x) = μ.val (L x)) ∧
    (ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a (L a3) μ' ∧
     PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none (L a3) μ' ∧
     PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none (L a3) μ' ∧
     PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) none (L a3) μ' ∧
     PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) none (L a3) μ') ∧
    BitInv Φ k a none none (L a3) μ' ∧
    (∀ u : ModV (compileProg Φ), (∀ z, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
    (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r))) := by
  subst hτ; subst hw
  intro μ' lift L
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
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

/-- Helper for `forallDispStage_step`: Branch B (unwinding the dispatcher back to `L pr`). -/
private theorem forallDispStage_step_partB' {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : ForallDispCfg val pc mc pr mbm om mbo oo im io kmain kother smain sother s0 s1)
    {a_stage a : Fin Φ.qprefix.length → Bool} {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hpad : PadsPaired Φ k μ)
    (hpm_other : (val = false → μ.val (.inl (.mod (emb (.inl (.m 1))))) = .inl (.mod (emb (.inl (.p 2))))) ∧
                 (val = true → μ.val (.inl (.mod (emb (.inl (.m 0))))) = .inl (.mod (emb (.inl (.p 0))))))
    (hav : a v = val) (hms : ModSound body a_stage a)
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
    ForallDispStepRes emb val pc mc pr mbm om mbo oo im io kmain kother smain sother a_stage a τ w μ hne hneq := by
  set lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
  set L := fun f => lift (.inl f)
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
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
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq _ _ .de rfl rfl hmc (match_symm hde)
        exact Or.inl ⟨none, L .de, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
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
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq .de .di .mbt rfl rfl hde hdi
        exact Or.inl ⟨none, L .mbt, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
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
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq .mbt .be _ rfl rfl hmbt hbe
        exact Or.inl ⟨none, L _, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hms,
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
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq _ _ _ rfl rfl hmbm hom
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

/-- Helper for `forallDispStage_step`: Branch A phases 1–5 (`di`, `bodyActive`, `mbt`, `bodyUnwind`, `be`). -/
private theorem forallDispStage_step_partA1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (ihB : ModActiveStepHyp hk body)
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : ForallDispCfg val pc mc pr mbm om mbo oo im io kmain kother smain sother s0 s1)
    {a_stage a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hav : a v = val)
    (hqF01 : PortQuietDiv Φ k v .f01 0 (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) none τ μ)
    (hqF10 : PortQuietDiv Φ k v .f10 0 (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) none τ μ)
    (hmc : μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pr))))
    (hde : μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl pc))))
    (hph :
      let L (f : ForallV) : QBFV Φ k := .inl (.mod (emb (.inl f)))
      let B := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let P (i : Fin 4) (pv : PortV) : QBFV Φ k := .inl (.mod (emb (.inr (.inr (i, pv)))))
      let qBody := ModQuietDiv Φ k body B none a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) := PortQuietDiv Φ k v kd sl (P i) none τ μ
      let qAll := qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧ qP 3 .f10 0
      (br = none ∧ a = a_stage ∧ τ = L .di ∧ μ.val (L .di) = L .di ∧
          μ.val (L .mbt) = L .be ∧ μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ qAll) ∨
      (μ.val (L .di) = B (ModV.ent body) ∧ μ.val (L .mbt) = L .be ∧ μ.val (L .mb0) = L .o0 ∧
          μ.val (L .mb1) = L .o1 ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧
          ModActive Φ k body (L .di) (L .be) B none a_stage a br τ μ) ∨
      (br = none ∧ τ = L .mbt ∧ μ.val (L .mbt) = L .mbt ∧
          μ.val (L .di) = B (ModV.ent body) ∧ μ.val (L .be) = B (ModV.out body) ∧
          μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧
          ModReturned Φ k body (L .di) (L .be) B a_stage a μ ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1) ∨
      (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = B (ModV.out body) ∧
          μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧
          ModUnwind Φ k body (L .be) B none a_stage a br τ μ ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1) ∨
      (br = none ∧ τ = L .be ∧ μ.val (L .be) = L .be ∧
          μ.val (L .di) = L .mbt ∧ μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧
          ModSound body a_stage a ∧ qAll))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ForallDispStepRes emb val pc mc pr mbm om mbo oo im io kmain kother smain sother a_stage a τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
  set B : ModV body → QBFV Φ k := fun z => lift (.inr (.inl z))
  set P : Fin 4 → PortV → QBFV Φ k := fun i pv => lift (.inr (.inr (i, pv)))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, rfl, rfl, hdi, hmbt, hmb0, hmb1, hqAll⟩ |
    ⟨hdi, hmbt, hmb0, hmb1, hq0, hq1, hmaB⟩ |
    ⟨rfl, rfl, hmbt, hdi, hbe, hmb0, hmb1, hretB, hq0, hq1⟩ |
    ⟨hdi, hbe, hmb0, hmb1, hmuB, hq0, hq1⟩ |
    ⟨rfl, rfl, hbe, hdi, hmb0, hmb1, hmsB, hqAll⟩
  · -- A1: τ = L .di
    have hmem := h1.1; rw [E.hpref (.inl .di)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0) | rfl) | hp1) | rfl) | hp2)
    · exfalso
      rcases hcfg with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact not_swants_of_first hk (tl := [L (.p 2)] ++ padBlock Φ k 0 ++ [L .di] ++ padBlock Φ k 1)
          (by rw [E.hpref (.inl .de), hde]; simp [modPref, L, lift, List.append_assoc]) h2
      · exact not_swants_of_before hk (l1 := [L (.p 0)]) (l2 := padBlock Φ k 0) (l3 := padBlock Φ k 1)
          (by rw [E.hpref (.inl .de), hde]; simp [modPref, L, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exfalso; exact not_swants_of_first hk (tl := [L .di] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .mbt), hmbt]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · obtain ⟨hmaB', hfr⟩ := modQuiet_enter body (caller := L .di) (ret := L .be)
        (fun u1 u2 h => by have := hinj h; cases this; rfl) (fun u h => by cases hinj h) hqAll.1 hdi hne hneq
      have hfrL : ∀ x : ForallV, x ≠ .di → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr (L x) (fun h => hx (by have := hinj h; cases this; rfl)) (fun u h => by cases hinj h)
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i pv => hfr (P i pv) (fun h => by cases hinj h) (fun u h => by cases hinj h)
      exact Or.inl ⟨none, μ.val (B (ModV.ent body)),
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide), hmc],
           by rw [hfrL .de (by decide), hde],
           Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
             by rw [hfrL .mbt (by decide), hmbt], by rw [hfrL .mb0 (by decide), hmb0],
             by rw [hfrL .mb1 (by decide), hmb1],
             portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hqAll.2.1),
             portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hqAll.2.2.1), hmaB'⟩)⟩⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun x _ _ _ _ h5 _ _ _ _ => hfrL x h5,
        fun u hu => hfr _ (fun h => hu (.inl .di) (by injection h with h; injection h))
          (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  · -- A2: bodyActive
    rcases ihB (modEmb_forallBody E) hbr_nb hacc hpad hmaB hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmaB', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, hbo, hmk⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun z h => by cases E.hinj h)
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) := fun i pv => hfr_mod _ (fun z h => by cases E.hinj h)
      exact Or.inl ⟨br', τ',
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc, hmc], by rw [hfrL .de, hde],
           Or.inr (Or.inl ⟨by rw [hfrL .di, hdi], by rw [hfrL .mbt, hmbt],
             by rw [hfrL .mb0, hmb0], by rw [hfrL .mb1, hmb1],
             portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hq1), hmaB'⟩)⟩⟩,
        hbit', fun x _ _ _ _ _ _ _ _ _ => hfrL x,
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · have hbe_mbt : μ.val (L .be) = L .mbt := match_symm hmbt
      have hfr : ∀ z : QBFV Φ k, z ≠ B (ModV.out body) → z ≠ L .be → z ≠ L .mbt → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hbo hne hneq h1' h2' (by rw [hbe_mbt]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .be → x ≠ .mbt → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => by cases hinj h) (fun h => h1' (by have := hinj h; cases this; rfl))
          (fun h => h2' (by have := hinj h; cases this; rfl))
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i pv => hfr (P i pv) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L .mbt,
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide) (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide), hmc],
           by rw [hfrL .de (by decide) (by decide), hde],
           Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
             by change μ'.val (L .mbt) = L .mbt; rw [← hbe_mbt]; exact blockingMove_apply_old μ hbo hne hneq (by rw [hbe_mbt]; exact fun h => by cases hinj h),
             by rw [hfrL .di (by decide) (by decide), hdi], blockingMove_apply_right μ hne hneq,
             by rw [hfrL .mb0 (by decide) (by decide), hmb0], by rw [hfrL .mb1 (by decide) (by decide), hmb1],
             hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _ (fun h => hu (by have := hinj h; cases this; rfl))
               (fun h => by cases hinj h) (fun h => by cases hinj h)),
             portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hq1)⟩))⟩⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun x _ _ _ _ _ h6 h7 _ _ => hfrL x h7 h6,
        fun u hu => hfr _ (fun h => hu (.inr (.inl (ModV.out body))) (by injection h with h; injection h))
          (fun h => hu (.inl .be) (by injection h with h; injection h))
          (fun h => hu (.inl .mbt) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- A3: τ = L .mbt
    have hmem := h1.1; rw [E.hpref (.inl .mbt)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0)
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0, L .mb1] ++ padBlock Φ k 2 ++ [P 0 .ent, P 1 .ent] ++ padBlock Φ k 3)
        (by rw [E.hpref (.inl .be), hbe]; simp [modPref, L, B, P, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L .mbt → z ≠ L .di → z ≠ B (ModV.ent body) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hmbt hne hneq h1' h2' (by rw [hdi]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .mbt → x ≠ .di → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => h1' (by have := hinj h; cases this; rfl))
          (fun h => h2' (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i pv => hfr (P i pv) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      have hbe_sing : μ'.val (B (ModV.ent body)) = B (ModV.ent body) := by
        have h : μ.val (L .di) = B (ModV.ent body) := hdi
        rw [← h]; exact blockingMove_apply_old μ hmbt hne hneq (by rw [h]; exact fun h => by cases hinj h)
      exact Or.inl ⟨none, B (ModV.ent body),
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide) (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide), hmc],
           by rw [hfrL .de (by decide) (by decide), hde],
           Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_right μ hne hneq,
             by rw [hfrL .be (by decide) (by decide), hbe],
             by rw [hfrL .mb0 (by decide) (by decide), hmb0], by rw [hfrL .mb1 (by decide) (by decide), hmb1],
             modReturned_startUnwind body hretB hbe_sing (fun u hu => hfr _ (fun h => by cases hinj h)
               (fun h => by cases hinj h) (fun h => hu (by have := hinj h; cases this; rfl))),
             portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hq1)⟩)))⟩⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun x _ _ _ _ h5 h6 _ _ _ => hfrL x h6 h5,
        fun u hu => hfr _ (fun h => hu (.inl .mbt) (by injection h with h; injection h))
          (fun h => hu (.inl .di) (by injection h with h; injection h))
          (fun h => hu (.inr (.inl (ModV.ent body))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  · -- A4: ModUnwind body
    rcases modUnwind_step hk body (modEmb_forallBody E) hbr_nb hacc hpad hmuB hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmuB', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hmsB, hqB', hbe_sing, hbit', hfr_z⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun z h => by cases E.hinj h)
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) := fun i pv => hfr_mod _ (fun z h => by cases E.hinj h)
      exact Or.inl ⟨br', τ',
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc, hmc], by rw [hfrL .de, hde],
           Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di, hdi], by rw [hfrL .be, hbe],
             by rw [hfrL .mb0, hmb0], by rw [hfrL .mb1, hmb1], hmuB',
             portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hq1)⟩)))⟩⟩,
        hbit', fun x _ _ _ _ _ _ _ _ _ => hfrL x,
        fun u hu => hfr_mod u (fun z => hu (.inr (.inl z))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .de] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
        (by rw [E.hpref (.inl .di), hdi]; simp [modPref, L, lift, List.append_assoc]) h2
    · have hfrL : ∀ x : ForallV, x ≠ .be → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr_z (L x) (fun z h => by cases hinj h) (fun h => hx (by have := hinj h; cases this; rfl))
      have hfrP : ∀ i pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i pv => hfr_z (P i pv) (fun z h => by cases hinj h) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L .be,
        ⟨hav, portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
         portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10),
         Or.inl ⟨by rw [hfrL mc (by rcases hcfg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide), hmc],
           by rw [hfrL .de (by decide), hde],
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hbe_sing,
             by rw [hfrL .di (by decide), hdi], by rw [hfrL .mb0 (by decide), hmb0],
             by rw [hfrL .mb1 (by decide), hmb1], hmsB,
             ⟨hqB', portQuietDiv_congr (hfrP 0) (portQuietDiv_change_τ hq0),
              portQuietDiv_congr (hfrP 1) (portQuietDiv_change_τ hq1),
              portQuietDiv_congr (hfrP 2) (portQuietDiv_change_τ hqF01),
              portQuietDiv_congr (hfrP 3) (portQuietDiv_change_τ hqF10)⟩⟩))))⟩⟩,
        hbit', fun x _ _ _ _ _ _ h7 _ _ => hfrL x h7,
        fun u hu => hfr_z _ (fun z h => hu (.inr (.inl z)) (by injection h with h; injection h))
          (fun h => hu (.inl .be) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩
  · -- A5: τ = L .be
    have hmem := h1.1; rw [E.hpref (.inl .be)] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((((rfl | hp0) | rfl) | hp1) | (rfl | rfl)) | hp2) | (rfl | rfl)) | hp3)
    · exfalso; exact modQuiet_out_not_swants_ret hk body (modEmb_forallBody E) hqAll.1 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl .mbt)]; simp [modPref, L, lift]) (match_symm hdi) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · exfalso; exact not_swants_of_first hk (tl := [L .be] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .mb0), hmb0]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_first hk (tl := [L .be] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl .mb1), hmb1]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
    · -- w = P 0 .ent (Port r0)
      obtain ⟨hpa0, hfr⟩ := modQuiet_enter (.port v .r0 s0) (caller := L .be) (ret := L .o0)
        (fun u1 u2 h => by have := hinj h; cases this; rfl) (fun u h => by cases hinj h) hqAll.2.1 hbe hne hneq
      have hfrL : ∀ x : ForallV, x ≠ .be → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr (L x) (fun h => hx (by have := hinj h; cases this; rfl)) (fun u h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr (B z) (fun h => by cases hinj h) (fun u h => by cases hinj h)
      have hfrP : ∀ i, i ≠ (0 : Fin 4) → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun u h => hi (by have := hinj h; cases this; rfl))
      rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨none, μ.val (P 0 .ent),
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL (.m 0) (by decide), hmc], by rw [hfrL .de (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di (by decide), hdi],
               blockingMove_apply_left μ hne hneq, by rw [hfrL .mb0 (by decide), hmb0],
               by rw [hfrL .mb1 (by decide), hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
               portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hqAll.2.2.1), hpa0⟩)))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ h7 _ _ => hfrL x h7,
          fun u hu => hfr _ (fun h => hu (.inl .be) (by injection h with h; injection h))
            (fun pv h => hu (.inr (.inr (0, pv))) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
      · exact Or.inl ⟨none, μ.val (P 0 .ent),
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL (.m 2) (by decide), hmc], by rw [hfrL .de (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di (by decide), hdi],
               blockingMove_apply_left μ hne hneq, by rw [hfrL .mb0 (by decide), hmb0],
               by rw [hfrL .mb1 (by decide), hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
               portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hqAll.2.2.1), hpa0⟩))))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ h7 _ _ => hfrL x h7,
          fun u hu => hfr _ (fun h => hu (.inl .be) (by injection h with h; injection h))
            (fun pv h => hu (.inr (.inr (0, pv))) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · -- w = P 1 .ent (Port r1)
      obtain ⟨hpa1, hfr⟩ := modQuiet_enter (.port v .r1 s1) (caller := L .be) (ret := L .o1)
        (fun u1 u2 h => by have := hinj h; cases this; rfl) (fun u h => by cases hinj h) hqAll.2.2.1 hbe hne hneq
      have hfrL : ∀ x : ForallV, x ≠ .be → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr (L x) (fun h => hx (by have := hinj h; cases this; rfl)) (fun u h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr (B z) (fun h => by cases hinj h) (fun u h => by cases hinj h)
      have hfrP : ∀ i, i ≠ (1 : Fin 4) → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun u h => hi (by have := hinj h; cases this; rfl))
      rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨none, μ.val (P 1 .ent),
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL (.m 0) (by decide), hmc], by rw [hfrL .de (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di (by decide), hdi],
               blockingMove_apply_left μ hne hneq, by rw [hfrL .mb0 (by decide), hmb0],
               by rw [hfrL .mb1 (by decide), hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
               portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hqAll.2.1), hpa1⟩))))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ h7 _ _ => hfrL x h7,
          fun u hu => hfr _ (fun h => hu (.inl .be) (by injection h with h; injection h))
            (fun pv h => hu (.inr (.inr (1, pv))) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
      · exact Or.inl ⟨none, μ.val (P 1 .ent),
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL (.m 2) (by decide), hmc], by rw [hfrL .de (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di (by decide), hdi],
               blockingMove_apply_left μ hne hneq, by rw [hfrL .mb0 (by decide), hmb0],
               by rw [hfrL .mb1 (by decide), hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
               portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hqAll.2.1), hpa1⟩)))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ h7 _ _ => hfrL x h7,
          fun u hu => hfr _ (fun h => hu (.inl .be) (by injection h with h; injection h))
            (fun pv h => hu (.inr (.inr (1, pv))) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 3 hp3 h2

/-- Helper wrapping `portActive_step` into `ModActiveStepRes`. -/
private theorem modActive_step_port {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller ret : QBFV Φ k} {emb : ModV (.port v kind slot) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.port v kind slot) caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hpa : PortActive Φ k v kind slot caller (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.port v kind slot) caller ret emb a_in a br τ w μ hne hneq := by
  have hf : findPort (compileProg Φ) v kind slot = some emb := E.hport v kind slot id (by simp [findPort])
  rcases portActive_step hk hf (fun pv => E.hpref pv) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq with
    ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ |
    ⟨rfl, rfl, rfl, hms, hout, hent, hde, hqs, hxin, hhc, htin, htq⟩
  · exact Or.inl ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩
  · exact Or.inr ⟨rfl, rfl, rfl, hout, fun μ₁ h1' h2' =>
      ⟨by cases kind <;> exact hms, by rw [h2' PortV.ent (by intro h; cases h), hent], h1',
       by rw [h2' PortV.d (by intro h; cases h), hde], by rw [h2' PortV.q (by intro h; cases h), hqs],
       by rw [h2' PortV.x (by intro h; cases h), hxin], by rw [h2' PortV.h (by intro h; cases h), hhc],
       sinkRest_congr (fun s => h2' (PortV.tin s) (by intro h; cases h)) htin,
       sinkRest_congr (fun s => h2' (PortV.tq s) (by intro h; cases h)) htq⟩⟩

/-- Helper for `forallDispStage_step`: Branch A phases 6–7 (`PortActive kmain`, `PortActive kother`). -/
private theorem forallDispStage_step_partA2 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : ForallDispCfg val pc mc pr mbm om mbo oo im io kmain kother smain sother s0 s1)
    {a_stage a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hav : a v = val)
    (hqF01 : PortQuietDiv Φ k v .f01 0 (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) none τ μ)
    (hqF10 : PortQuietDiv Φ k v .f10 0 (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) none τ μ)
    (hmc : μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pr))))
    (hde : μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl pc))))
    (hph :
      let L (f : ForallV) : QBFV Φ k := .inl (.mod (emb (.inl f)))
      let B := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let P (i : Fin 4) (pv : PortV) : QBFV Φ k := .inl (.mod (emb (.inr (.inr (i, pv)))))
      let qBody := ModQuietDiv Φ k body B none a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) := PortQuietDiv Φ k v kd sl (P i) none τ μ
      (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P im .ent ∧
          μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ ModSound body a_stage a ∧
          qBody ∧ qP io kother sother ∧
          PortActive Φ k v kmain smain (L .be) (P im) none a a br τ μ) ∨
      (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P io .ent ∧
          μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ ModSound body a_stage a ∧
          qBody ∧ qP im kmain smain ∧
          PortActive Φ k v kother sother (L .be) (P io) none a a br τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ForallDispStepRes emb val pc mc pr mbm om mbo oo im io kmain kother smain sother a_stage a τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
  set B : ModV body → QBFV Φ k := fun z => lift (.inr (.inl z))
  set P : Fin 4 → PortV → QBFV Φ k := fun i pv => lift (.inr (.inr (i, pv)))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with ⟨hdi, hbe, hmb0, hmb1, hmsB, hqB, hqO, hpa⟩ | ⟨hdi, hbe, hmb0, hmb1, hmsB, hqB, hqM, hpa⟩
  · -- A6: PortActive kmain
    have hmbm : μ.val (L mbm) = L om := by
      rcases hcfg with ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ <;> assumption
    have hmbo : μ.val (L mbo) = L oo := by
      rcases hcfg with ⟨_, _, _, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> assumption
    have hom_mbm : μ.val (L om) = L mbm := match_symm hmbm
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      have hres := by
        first
        | exact modActive_step_port hk (modEmb_forallPort0 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq
        | exact modActive_step_port hk (modEmb_forallPort1 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq
      rcases hres with ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, hout, hmk⟩
      · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun z h => by cases E.hinj h)
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
        exact Or.inl ⟨br', τ',
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _, hmc], by rw [hfrL .de, hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di, hdi], by rw [hfrL .be, hbe],
               by rw [hfrL .mb0, hmb0], by rw [hfrL .mb1, hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
               portQuietDiv_congr (hfrP _ (by decide)) (portQuietDiv_change_τ hqO), hpa'⟩)))))⟩⟩,
          hbit', fun x _ _ _ _ _ _ _ _ _ => hfrL x,
          fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (_, pv)))), hfr_root⟩
      · have hfr : ∀ z : QBFV Φ k, z ≠ P _ .out → z ≠ L _ → z ≠ L _ → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hout hne hneq h1' h2' (by rw [hom_mbm]; exact h3')
        have hfrL : ∀ x : ForallV, x ≠ _ → x ≠ _ → μ'.val (L x) = μ.val (L x) :=
          fun x h1' h2' => hfr (L x) (fun h => by cases hinj h)
            (fun h => h1' (by have := hinj h; cases this; rfl))
            (fun h => h2' (by have := hinj h; cases this; rfl))
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
          fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr (P i pv) (fun h => hi (by have := hinj h; cases this; rfl))
            (fun h => by cases hinj h) (fun h => by cases hinj h)
        exact Or.inl ⟨none, L _,
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _ (by decide) (by decide), hmc], by rw [hfrL .de (by decide) (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
               by dsimp only [L, lift] at hom_mbm ⊢; rw [← hom_mbm]; exact blockingMove_apply_old μ hout hne hneq (by rw [hom_mbm]; exact fun h => by cases hinj h),
               by rw [hfrL .di (by decide) (by decide), hdi], by rw [hfrL .be (by decide) (by decide), hbe],
               blockingMove_apply_right μ hne hneq,
               by rw [hfrL _ (by decide) (by decide), hmbo],
               hmsB,
               hmk μ' (blockingMove_apply_left μ hne hneq) (fun pv hpv => hfr _
                 (fun h => hpv (by have := hinj h; cases this; rfl))
                 (fun h => by cases hinj h) (fun h => by cases hinj h)),
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
               portQuietDiv_congr (hfrP _ (by decide)) (portQuietDiv_change_τ hqO)⟩)))))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ _ h8 h9 => hfrL x h9 h8,
          fun u hu => hfr _ (fun h => hu (.inr (.inr (_, .out))) (by injection h with h; injection h))
            (fun h => hu (.inl _) (by injection h with h; injection h))
            (fun h => hu (.inl _) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- A7: PortActive kother (cannot return because a v = val contradicts ModSound kother)
    have hmbo : μ.val (L mbo) = L oo := by
      rcases hcfg with ⟨_, _, _, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> assumption
    have hoo_mbo : μ.val (L oo) = L mbo := match_symm hmbo
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      have hres := by
        first
        | exact modActive_step_port hk (modEmb_forallPort1 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq
        | exact modActive_step_port hk (modEmb_forallPort0 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq
      rcases hres with ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, hout, hmk⟩
      · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun z h => by cases E.hinj h)
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
        exact Or.inl ⟨br', τ',
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _, hmc], by rw [hfrL .de, hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL .di, hdi], by rw [hfrL .be, hbe],
               by rw [hfrL .mb0, hmb0], by rw [hfrL .mb1, hmb1], hmsB,
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
               portQuietDiv_congr (hfrP _ (by decide)) (portQuietDiv_change_τ hqM), hpa'⟩))))))⟩⟩,
          hbit', fun x _ _ _ _ _ _ _ _ _ => hfrL x,
          fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (_, pv)))), hfr_root⟩
      · exfalso
        have hret := hmk μ' (blockingMove_apply_left μ hne hneq) (fun pv hpv =>
          blockingMove_apply_other' μ hout hne hneq
            (fun h => hpv (by have := hinj h; cases this; rfl))
            (fun h => by cases hinj h) (by rw [hoo_mbo]; exact fun h => by cases hinj h))
        exact absurd (hret.1.1.symm.trans hav) (by decide)

/-- Helper for `forallDispStage_step`: Branch A phases 8–10 (`mbm`, `PortUnwind kmain`, `om`). -/
private theorem forallDispStage_step_partA3 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : ForallDispCfg val pc mc pr mbm om mbo oo im io kmain kother smain sother s0 s1)
    {a_stage a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hav : a v = val)
    (hqF01 : PortQuietDiv Φ k v .f01 0 (fun pv => .inl (.mod (emb (.inr (.inr (2, pv)))))) none τ μ)
    (hqF10 : PortQuietDiv Φ k v .f10 0 (fun pv => .inl (.mod (emb (.inr (.inr (3, pv)))))) none τ μ)
    (hmc : μ.val (.inl (.mod (emb (.inl mc)))) = .inl (.mod (emb (.inl pr))))
    (hde : μ.val (.inl (.mod (emb (.inl .de)))) = .inl (.mod (emb (.inl pc))))
    (hph :
      let L (f : ForallV) : QBFV Φ k := .inl (.mod (emb (.inl f)))
      let B := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let P (i : Fin 4) (pv : PortV) : QBFV Φ k := .inl (.mod (emb (.inr (.inr (i, pv)))))
      let qBody := ModQuietDiv Φ k body B none a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) := PortQuietDiv Φ k v kd sl (P i) none τ μ
      let qAll := qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧ qP 3 .f10 0
      (br = none ∧ τ = L mbm ∧ μ.val (L mbm) = L mbm ∧
          μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P im .ent ∧ μ.val (L om) = P im .out ∧
          μ.val (L mbo) = L oo ∧ ModSound body a_stage a ∧
          PortReturned v kmain (L .be) (L om) (P im) a a μ ∧ qBody ∧ qP io kother sother) ∨
      (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm ∧ μ.val (L om) = P im .out ∧
          μ.val (L mbo) = L oo ∧ ModSound body a_stage a ∧
          PortUnwind Φ k v kmain smain (L om) (P im) none a a br τ μ ∧ qBody ∧ qP io kother sother) ∨
      (br = none ∧ τ = L om ∧ μ.val (L om) = L om ∧
          μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm ∧ μ.val (L mbo) = L oo ∧
          ModSound body a_stage a ∧ qAll))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ForallDispStepRes emb val pc mc pr mbm om mbo oo im io kmain kother smain sother a_stage a τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
  set B : ModV body → QBFV Φ k := fun z => lift (.inr (.inl z))
  set P : Fin 4 → PortV → QBFV Φ k := fun i pv => lift (.inr (.inr (i, pv)))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rcases hph with
      ⟨rfl, rfl, hmbm, hdi, hbe, hom, hmbo, hmsB, hretP, hqB, hqO⟩ |
      ⟨hdi, hbe, hom, hmbo, hmsB, hpu, hqB, hqO⟩ |
      ⟨rfl, rfl, hom, hdi, hbe, hmbo, hmsB, hqAll⟩
    · -- A8: τ = L mbm
      have hmem := h1.1; rw [E.hpref (.inl _)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | hp0)
      · exfalso
        first
        | exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .mb0] ++ padBlock Φ k 1 ++ [L (.p 1)] ++ padBlock Φ k 2)
            (by rw [E.hpref (.inl .o0), hom]; simp [modPref, L, P, lift, List.append_assoc]) h2
        | exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L .mb1] ++ padBlock Φ k 1 ++ [L (.p 3)] ++ padBlock Φ k 2)
            (by rw [E.hpref (.inl .o1), hom]; simp [modPref, L, P, lift, List.append_assoc]) h2
      · have hfr : ∀ z : QBFV Φ k, z ≠ L _ → z ≠ L .be → z ≠ P _ .ent → μ'.val z = μ.val z :=
          fun z h1' h2' h3' => blockingMove_apply_other' μ hmbm hne hneq h1' h2' (by rw [hbe]; exact h3')
        have hfrL : ∀ x : ForallV, x ≠ _ → x ≠ .be → μ'.val (L x) = μ.val (L x) :=
          fun x h1' h2' => hfr (L x) (fun h => h1' (by have := hinj h; cases this; rfl))
            (fun h => h2' (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
          fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun h => by cases hinj h)
            (fun h => hi (by have := hinj h; cases this; rfl))
        have hent_sing := blockingMove_apply_old μ hmbm hne hneq (by rw [hbe]; exact fun h => by cases hinj h)
        rw [hbe] at hent_sing
        exact Or.inl ⟨none, P _ .ent,
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _ (by decide) (by decide), hmc], by rw [hfrL .de (by decide) (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
               by rw [hfrL .di (by decide) (by decide), hdi], blockingMove_apply_right μ hne hneq,
               by rw [hfrL _ (by decide) (by decide), hom], by rw [hfrL _ (by decide) (by decide), hmbo], hmsB,
               modReturned_startUnwind (.port v _ _) hretP hent_sing (fun pv hpv => hfr _
                 (fun h => by cases hinj h) (fun h => by cases hinj h)
                 (fun h => hpv (by have := hinj h; cases this; rfl))),
               modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
               portQuietDiv_congr (hfrP _ (by decide)) (portQuietDiv_change_τ hqO)⟩))))))))⟩⟩,
          ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
          fun x _ _ _ _ _ _ h7 h8 _ => hfrL x h8 h7,
          fun u hu => hfr _ (fun h => hu (.inl _) (by injection h with h; injection h))
            (fun h => hu (.inl .be) (by injection h with h; injection h))
            (fun h => hu (.inr (.inr (_, .ent))) (by injection h with h; injection h)),
          fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · -- A9: PortUnwind kmain
      have hres := by
        first
        | exact modUnwind_step hk (.port v .r0 _) (modEmb_forallPort0 E) hbr_nb hacc hpad hpu hbit hw_ne h1 h2 hne hneq
        | exact modUnwind_step hk (.port v .r1 _) (modEmb_forallPort1 E) hbr_nb hacc hpad hpu hbit hw_ne h1 h2 hne hneq
      rcases hres with ⟨br', τ', hpu', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, _, hqP', hom_sing, hbit', hfr_z⟩
      · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun pv h => by cases E.hinj h)
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
        exact Or.inl ⟨br', τ',
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _, hmc], by rw [hfrL .de, hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
               by rw [hfrL .di, hdi], by rw [hfrL .be, hbe], by rw [hfrL _, hom], by rw [hfrL _, hmbo], hmsB,
               hpu', modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
               portQuietDiv_congr (hfrP _ (by decide)) (portQuietDiv_change_τ hqO)⟩))))))))⟩⟩,
          hbit', fun x _ _ _ _ _ _ _ _ _ => hfrL x,
          fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (_, pv)))), hfr_root⟩
      · exfalso
        first
        | (refine not_swants_of_before hk (l1 := [B (ModV.out body)] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1)
             (l2 := [L .mb1] ++ padBlock Φ k 2) (l3 := [P 1 .ent] ++ padBlock Φ k 3) ?_ h2
           rw [E.hpref (.inl .be), hbe]; simp [modPref, ModV.ent, L, B, P, lift, List.append_assoc, List.cons_append]; done)
        | (refine not_swants_of_before hk (l1 := [B (ModV.out body)] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [L .mb0])
             (l2 := padBlock Φ k 2 ++ [P 0 .ent]) (l3 := padBlock Φ k 3) ?_ h2
           rw [E.hpref (.inl .be), hbe]; simp [modPref, ModV.ent, L, B, P, lift, List.append_assoc, List.cons_append])
      · have hfrL : ∀ x : ForallV, x ≠ _ → μ'.val (L x) = μ.val (L x) :=
          fun x hx => hfr_z (L x) (fun pv h => by cases hinj h) (fun h => hx (by have := hinj h; cases this; rfl))
        have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
          fun z => hfr_z (B z) (fun pv h => by cases hinj h) (fun h => by cases hinj h)
        have hfrP : ∀ i : Fin 4, i ≠ _ → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
          fun i hi pv => hfr_z (P i pv) (fun pv' h => hi (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
        exact Or.inl ⟨none, L _,
          ⟨hav, portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
           portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10),
           Or.inl ⟨by rw [hfrL _ (by decide), hmc], by rw [hfrL .de (by decide), hde],
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hom_sing,
               by rw [hfrL .di (by decide), hdi], by rw [hfrL .be (by decide), hbe], by rw [hfrL _ (by decide), hmbo], hmsB,
               ⟨modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
                by first | exact hqP' | exact portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hqO),
                by first | exact portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hqO) | exact hqP',
                portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqF01),
                portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqF10)⟩⟩))))))))⟩⟩,
          hbit', fun x _ _ _ _ _ _ _ _ h9 => hfrL x h9,
          fun u hu => hfr_z _ (fun pv h => hu (.inr (.inr (_, pv))) (by injection h with h; injection h))
            (fun h => hu (.inl _) (by injection h with h; injection h)),
          fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩
    · -- A10: τ = L om
      have hmem := h1.1; rw [E.hpref (.inl _)] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((rfl | hp0) | rfl) | hp1) | rfl) | hp2)
      · exfalso
        first
        | exact portRest_out_not_swants_ret hk (by simpa [modPref] using E.hpref (.inr (.inr (0, .out)))) hqAll.2.1 h2
        | exact portRest_out_not_swants_ret hk (by simpa [modPref] using E.hpref (.inr (.inr (1, .out)))) hqAll.2.2.1 h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
      · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
          (by rw [E.hpref (.inl _)]; simp [modPref, L, lift]) (match_symm hbe) h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq _ _ _ rfl rfl hom (match_symm hmc)
        exact Or.inl ⟨none, L _, ⟨hav, hq'.2.2.2.1, hq'.2.2.2.2, Or.inr ⟨rfl, rfl, hmsB,
          blockingMove_apply_left μ hne hneq, by rw [hfrL _ (by decide) (by decide) (by decide), hmbo], hq',
          Or.inl ⟨rfl, by dsimp only [L, lift]; rw [← match_symm hmc]; exact blockingMove_apply_old μ hom hne hneq (by rw [match_symm hmc]; exact fun h => by cases hinj h),
            by rw [hfrL .de (by decide) (by decide) (by decide), hde],
            by rw [hfrL .di (by decide) (by decide) (by decide), hdi],
            by rw [hfrL .be (by decide) (by decide) (by decide), hbe]⟩⟩⟩,
          hbit', fun x h1' _ h3' _ _ _ _ _ h9' => hfrL x h9' h3' h1', hfm, hfr⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2

/-- Combined step lemma for `ForallDispStage` (both Stage 0 and Stage 2). -/
private theorem forallDispStage_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (ihB : ModActiveStepHyp hk body)
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    (hcfg : ForallDispCfg val pc mc pr mbm om mbo oo im io kmain kother smain sother s0 s1)
    {a_stage a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hpm_other : (val = false → μ.val (.inl (.mod (emb (.inl (.m 1))))) = .inl (.mod (emb (.inl (.p 2))))) ∧
                 (val = true → μ.val (.inl (.mod (emb (.inl (.m 0))))) = .inl (.mod (emb (.inl (.p 0))))))
    (hds : ForallDispStage Φ k v s0 s1 body (fun z => .inl (.mod (emb z)))
      val pc mc pr mbm om mbo oo im io kmain kother smain sother none a_stage a br τ μ
      (ModActive Φ k body (.inl (.mod (emb (.inl .di)))) (.inl (.mod (emb (.inl .be))))
        (fun z => .inl (.mod (emb (.inr (.inl z))))) none a_stage a br τ μ))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ForallDispStepRes emb val pc mc pr mbm om mbo oo im io kmain kother smain sother a_stage a τ w μ hne hneq := by
  rcases hds with ⟨hav, hqF01, hqF10, ⟨hmc, hde, hA⟩ | ⟨_, rfl, hms, hom, hmbo, hqAll, hb⟩⟩
  · rcases hA with ha1 | h2' | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · exact forallDispStage_step_partA1 hk ihB E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inl ha1.2) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA1 hk ihB E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inl h2')) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA1 hk ihB E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inr (Or.inl h3.2))) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA1 hk ihB E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inr (Or.inr (Or.inl h4)))) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA1 hk ihB E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inr (Or.inr (Or.inr h5.2)))) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA2 hk E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inl h6) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA2 hk E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr h7) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA3 hk E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inl h8.2) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA3 hk E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inl h9)) hbit hw_ne h1 h2 hne hneq
    · exact forallDispStage_step_partA3 hk E hcfg hbr_nb hacc hpad hav hqF01 hqF10 hmc hde (Or.inr (Or.inr h10.2)) hbit hw_ne h1 h2 hne hneq
  · exact forallDispStage_step_partB' hk E hcfg hpad hpm_other hav hms hom hmbo hqAll hb hbit h1 h2 hne hneq

/-- Helper for `modActive_step`: `Forall` Stage 1 (`F01` flip stage, 5 sub-phases). -/
private theorem modActive_step_forall_s1 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {a_in a a1 : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller) (hain : a_in v = false)
    (hrest : ForallDispRest (fun f => .inl (.mod (emb (.inl f)))) μ)
    (hm0 : μ.val (.inl (.mod (emb (.inl (.m 0))))) = .inl (.mod (emb (.inl (.p 0)))))
    (hm2 : μ.val (.inl (.mod (emb (.inl (.m 2))))) = .inl (.mod (emb (.inl (.p 3)))))
    (hm3 : μ.val (.inl (.mod (emb (.inl (.m 3))))) = .inl (.mod (emb (.inl (.p 4)))))
    (hms1 : ModSound body a_in a1) (ha1v : a1 v = false)
    (hph :
      let L (f : ForallV) : QBFV Φ k := .inl (.mod (emb (.inl f)))
      let B := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let P (i : Fin 4) (pv : PortV) : QBFV Φ k := .inl (.mod (emb (.inr (.inr (i, pv)))))
      let qBody := ModQuietDiv Φ k body B none a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) := PortQuietDiv Φ k v kd sl (P i) none τ μ
      let qAll := qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧ qP 3 .f10 0
      (br = none ∧ a = a1 ∧ τ = L (.p 1) ∧ μ.val (L (.p 1)) = L (.p 1) ∧
          μ.val (L (.m 1)) = L (.p 2) ∧ qAll) ∨
      (μ.val (L (.p 1)) = P 2 .ent ∧ μ.val (L (.m 1)) = L (.p 2) ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 3 .f10 0 ∧
          PortActive Φ k v .f01 0 (L (.p 1)) (P 2) none a1 a br τ μ) ∨
      (br = none ∧ τ = L (.m 1) ∧ μ.val (L (.m 1)) = L (.m 1) ∧
          μ.val (L (.p 1)) = P 2 .ent ∧ μ.val (L (.p 2)) = P 2 .out ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 3 .f10 0 ∧
          PortReturned v .f01 (L (.p 1)) (L (.p 2)) (P 2) a1 a μ) ∨
      (μ.val (L (.m 1)) = L (.p 1) ∧ μ.val (L (.p 2)) = P 2 .out ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 3 .f10 0 ∧
          PortUnwind Φ k v .f01 0 (L (.p 2)) (P 2) none a1 a br τ μ) ∨
      (br = none ∧ a = Function.update a1 v true ∧ τ = L (.p 2) ∧
          μ.val (L (.p 2)) = L (.p 2) ∧ μ.val (L (.m 1)) = L (.p 1) ∧ qAll))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.forallVar v s0 s1 body) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
  set B : ModV body → QBFV Φ k := fun z => lift (.inr (.inl z))
  set P : Fin 4 → PortV → QBFV Φ k := fun i pv => lift (.inr (.inr (i, pv)))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, rfl, rfl, hp1, hm1, hqAll⟩ |
    ⟨hp1, hm1, hqB, hq0, hq1, hq3, hpa⟩ |
    ⟨rfl, rfl, hm1, hp1, hp2, hqB, hq0, hq1, hq3, hretP⟩ |
    ⟨hm1, hp2, hqB, hq0, hq1, hq3, hpu⟩ |
    ⟨rfl, rfl, rfl, hp2, hm1, hqAll⟩
  · -- S1.1: τ = L (.p 1)
    have hmem := h1.1; rw [E.hpref (.inl (.p 1))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((((rfl | hp0') | rfl) | hp1') | rfl) | hp2') | rfl) | hp3')
    · exfalso; exact not_swants_of_before hk
        (l1 := [P 0 .out] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
        (by rw [E.hpref (.inl .o0), match_symm hrest.2.2.1]; simp [modPref, L, P, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 0))]; simp [modPref, L, lift]) hm0 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exfalso; exact not_swants_of_first hk (tl := [L (.p 1)] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 1)), hm1]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
    · obtain ⟨hpa', hfr⟩ := modQuiet_enter (.port v .f01 0) (caller := L (.p 1)) (ret := L (.p 2))
        (fun u1 u2 h => by have := hinj h; cases this; rfl) (fun u h => by cases hinj h) hqAll.2.2.2.1 hp1 hne hneq
      have hfrL : ∀ x : ForallV, x ≠ .p 1 → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr (L x) (fun h => hx (by have := hinj h; cases this; rfl)) (fun u h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr (B z) (fun h => by cases hinj h) (fun u h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun u h => hi (by have := hinj h; cases this; rfl))
      exact Or.inl ⟨none, μ.val (P 2 .ent),
        ⟨by rw [hfrL .ent (by decide), hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de (by decide), hrest.1], by rw [hfrL .mbt (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide), hrest.2.2.1], by rw [hfrL .mb1 (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide), hm0], by rw [hfrL (.m 2) (by decide), hm2],
           by rw [hfrL (.m 3) (by decide), hm3], a, hms1, ha1v,
           Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq, by rw [hfrL (.m 1) (by decide), hm1],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hqAll.2.1),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hqAll.2.2.1),
             portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hqAll.2.2.2.2), hpa'⟩)⟩))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl (.p 1)) (by injection h with h; injection h))
          (fun pv h => hu (.inr (.inr (2, pv))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 3 hp3' h2
  · -- S1.2: PortActive f01
    rcases modActive_step_port hk (modEmb_forallPort2 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, hout, hmk⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
      exact Or.inl ⟨br', τ',
        ⟨by rw [hfrL .ent, hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de, hrest.1], by rw [hfrL .mbt, hrest.2.1],
           by rw [hfrL .mb0, hrest.2.2.1], by rw [hfrL .mb1, hrest.2.2.2]⟩,
           by rw [hfrL (.m 0), hm0], by rw [hfrL (.m 2), hm2], by rw [hfrL (.m 3), hm3], a1, hms1, ha1v,
           Or.inr (Or.inl ⟨by rw [hfrL (.p 1), hp1], by rw [hfrL (.m 1), hm1],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hq3), hpa'⟩)⟩))⟩,
        hbit', fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (2, pv)))), hfr_root⟩
    · have hp2_m1 : μ.val (L (.p 2)) = L (.m 1) := match_symm hm1
      have hfr : ∀ z : QBFV Φ k, z ≠ P 2 .out → z ≠ L (.p 2) → z ≠ L (.m 1) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hout hne hneq h1' h2' (by rw [hp2_m1]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .p 2 → x ≠ .m 1 → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => by cases hinj h)
          (fun h => h1' (by have := hinj h; cases this; rfl)) (fun h => h2' (by have := hinj h; cases this; rfl))
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
        fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => hi (by have := hinj h; cases this; rfl))
          (fun h => by cases hinj h) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L (.m 1),
        ⟨by rw [hfrL .ent (by decide) (by decide), hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de (by decide) (by decide), hrest.1],
           by rw [hfrL .mbt (by decide) (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide) (by decide), hrest.2.2.1],
           by rw [hfrL .mb1 (by decide) (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide) (by decide), hm0],
           by rw [hfrL (.m 2) (by decide) (by decide), hm2],
           by rw [hfrL (.m 3) (by decide) (by decide), hm3], a1, hms1, ha1v,
           Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
             by change μ'.val (L (.m 1)) = L (.m 1); rw [← hp2_m1]; exact blockingMove_apply_old μ hout hne hneq (by rw [hp2_m1]; exact fun h => by cases hinj h),
             by rw [hfrL (.p 1) (by decide) (by decide), hp1], blockingMove_apply_right μ hne hneq,
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hq3),
             hmk μ' (blockingMove_apply_left μ hne hneq) (fun pv hpv => hfr _
               (fun h => hpv (by have := hinj h; cases this; rfl))
               (fun h => by cases hinj h) (fun h => by cases hinj h))⟩))⟩))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inr (2, .out))) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 2)) (by injection h with h; injection h))
          (fun h => hu (.inl (.m 1)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- S1.3: τ = L (.m 1)
    have hmem := h1.1; rw [E.hpref (.inl (.m 1))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 2) ∨ w = L (.p 1)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1 ++ [L (.m 2)] ++ padBlock Φ k 2 ++ [L .de] ++ padBlock Φ k 3)
        (by rw [E.hpref (.inl (.p 2)), hp2]; simp [modPref, L, P, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L (.m 1) → z ≠ L (.p 1) → z ≠ P 2 .ent → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm1 hne hneq h1' h2' (by rw [hp1]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .m 1 → x ≠ .p 1 → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => h1' (by have := hinj h; cases this; rfl))
          (fun h => h2' (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
        fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun h => by cases hinj h)
          (fun h => hi (by have := hinj h; cases this; rfl))
      have hent_sing := blockingMove_apply_old μ hm1 hne hneq (by rw [hp1]; exact fun h => by cases hinj h)
      rw [hp1] at hent_sing
      exact Or.inl ⟨none, P 2 .ent,
        ⟨by rw [hfrL .ent (by decide) (by decide), hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de (by decide) (by decide), hrest.1],
           by rw [hfrL .mbt (by decide) (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide) (by decide), hrest.2.2.1],
           by rw [hfrL .mb1 (by decide) (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide) (by decide), hm0],
           by rw [hfrL (.m 2) (by decide) (by decide), hm2],
           by rw [hfrL (.m 3) (by decide) (by decide), hm3], a1, hms1, ha1v,
           Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
             by rw [hfrL (.p 2) (by decide) (by decide), hp2],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hq3),
             modReturned_startUnwind (.port v .f01 0) hretP hent_sing (fun pv hpv => hfr _
               (fun h => by cases hinj h) (fun h => by cases hinj h)
               (fun h => hpv (by have := hinj h; cases this; rfl)))⟩)))⟩))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl (.m 1)) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 1)) (by injection h with h; injection h))
          (fun h => hu (.inr (.inr (2, .ent))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- S1.4: PortUnwind f01
    rcases modUnwind_step hk (.port v .f01 0) (modEmb_forallPort2 E) hbr_nb hacc hpad hpu hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpu', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms_f, hq2', hp2_sing, hbit', hfr_z⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
      exact Or.inl ⟨br', τ',
        ⟨by rw [hfrL .ent, hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de, hrest.1], by rw [hfrL .mbt, hrest.2.1],
           by rw [hfrL .mb0, hrest.2.2.1], by rw [hfrL .mb1, hrest.2.2.2]⟩,
           by rw [hfrL (.m 0), hm0], by rw [hfrL (.m 2), hm2], by rw [hfrL (.m 3), hm3], a1, hms1, ha1v,
           Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL (.m 1), hm1], by rw [hfrL (.p 2), hp2],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hq3), hpu'⟩)))⟩))⟩,
        hbit', fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (2, pv)))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1)
        (l2 := padBlock Φ k 2) (l3 := padBlock Φ k 3)
        (by rw [E.hpref (.inl (.p 1)), match_symm hm1]; simp [modPref, ModV.ent, L, lift, List.append_assoc]) h2
    · have hfrL : ∀ x : ForallV, x ≠ .p 2 → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr_z (L x) (fun pv h => by cases hinj h) (fun h => hx (by have := hinj h; cases this; rfl))
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_z (B z) (fun pv h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 2 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_z (P i pv) (fun pv' h => hi (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L (.p 2),
        ⟨by rw [hfrL .ent (by decide), hent], hain,
         Or.inr (Or.inr (Or.inl ⟨⟨by rw [hfrL .de (by decide), hrest.1], by rw [hfrL .mbt (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide), hrest.2.2.1], by rw [hfrL .mb1 (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide), hm0], by rw [hfrL (.m 2) (by decide), hm2],
           by rw [hfrL (.m 3) (by decide), hm3], a1, hms1, ha1v,
           Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hms_f, rfl, hp2_sing, by rw [hfrL (.m 1) (by decide), hm1],
             ⟨modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
              portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
              portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1), hq2',
              portQuietDiv_congr (hfrP 3 (by decide)) (portQuietDiv_change_τ hq3)⟩⟩)))⟩))⟩,
        hbit',
        fun u hu => hfr_z _ (fun pv h => hu (.inr (.inr (2, pv))) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 2)) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩
  · -- S1.5: τ = L (.p 2) -> enters Stage 2 at L .de
    have hmem := h1.1; rw [E.hpref (.inl (.p 2))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((((rfl | hp0') | rfl) | hp1') | rfl) | hp2') | rfl) | hp3')
    · exfalso; exact portRest_out_not_swants_ret hk (by simpa [modPref] using E.hpref (.inr (.inr (2, .out)))) hqAll.2.2.2.1 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 1))]; simp [modPref, L, lift]) hm1 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exfalso; exact not_swants_of_first hk (tl := [L (.p 2)] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 2)), hm2]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
    · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq (.p 2) .de .di rfl rfl hp2 hrest.1
      have hdi_sing := blockingMove_apply_old μ hp2 hne hneq (by rw [hrest.1]; exact fun h => by cases hinj h)
      rw [hrest.1] at hdi_sing
      exact Or.inl ⟨none, L .di,
        ⟨by rw [hfrL .ent (by decide) (by decide) (by decide), hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0],
           by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1],
           by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3], a1, hms1, ha1v,
           ⟨by simp, hq'.2.2.2.1, hq'.2.2.2.2,
            Or.inl ⟨by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
              blockingMove_apply_right μ hne hneq,
              Or.inl ⟨rfl, rfl, rfl, rfl, hdi_sing,
                by rw [hfrL .mbt (by decide) (by decide) (by decide), hrest.2.1],
                by rw [hfrL .mb0 (by decide) (by decide) (by decide), hrest.2.2.1],
                by rw [hfrL .mb1 (by decide) (by decide) (by decide), hrest.2.2.2], hq'⟩⟩⟩⟩)))⟩,
        hbit', hfm, hfr⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 3 hp3' h2

/-- Helper for `modActive_step`: `Forall` Stage 3 (`F10` flip stage + `p 4` exit, 5 sub-phases). -/
private theorem modActive_step_forall_s3 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller ret : QBFV Φ k} {emb : ModV (.forallVar v s0 s1 body) → ModV (compileProg Φ)}
    (E : ModEmb Φ k (.forallVar v s0 s1 body) caller ret emb)
    {a_in a a1 a3 : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hent : μ.val (.inl (.mod (emb (.inl .ent)))) = caller) (hain : a_in v = false)
    (hrest : ForallDispRest (fun f => .inl (.mod (emb (.inl f)))) μ)
    (hm0 : μ.val (.inl (.mod (emb (.inl (.m 0))))) = .inl (.mod (emb (.inl (.p 0)))))
    (hm1 : μ.val (.inl (.mod (emb (.inl (.m 1))))) = .inl (.mod (emb (.inl (.p 1)))))
    (hm2 : μ.val (.inl (.mod (emb (.inl (.m 2))))) = .inl (.mod (emb (.inl (.p 2)))))
    (hms1 : ModSound body a_in a1) (ha1v : a1 v = false)
    (hms3 : ModSound body (Function.update a1 v true) a3) (ha3v : a3 v = true)
    (hph :
      let L (f : ForallV) : QBFV Φ k := .inl (.mod (emb (.inl f)))
      let B := fun z => (.inl (.mod (emb (.inr (.inl z)))) : QBFV Φ k)
      let P (i : Fin 4) (pv : PortV) : QBFV Φ k := .inl (.mod (emb (.inr (.inr (i, pv)))))
      let qBody := ModQuietDiv Φ k body B none a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) := PortQuietDiv Φ k v kd sl (P i) none τ μ
      let qAll := qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧ qP 3 .f10 0
      (br = none ∧ a = a3 ∧ τ = L (.p 3) ∧ μ.val (L (.p 3)) = L (.p 3) ∧
          μ.val (L (.m 3)) = L (.p 4) ∧ qAll) ∨
      (μ.val (L (.p 3)) = P 3 .ent ∧ μ.val (L (.m 3)) = L (.p 4) ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧
          PortActive Φ k v .f10 0 (L (.p 3)) (P 3) none a3 a br τ μ) ∨
      (br = none ∧ τ = L (.m 3) ∧ μ.val (L (.m 3)) = L (.m 3) ∧
          μ.val (L (.p 3)) = P 3 .ent ∧ μ.val (L (.p 4)) = P 3 .out ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧
          PortReturned v .f10 (L (.p 3)) (L (.p 4)) (P 3) a3 a μ) ∨
      (μ.val (L (.m 3)) = L (.p 3) ∧ μ.val (L (.p 4)) = P 3 .out ∧
          qBody ∧ qP 0 .r0 s0 ∧ qP 1 .r1 s1 ∧ qP 2 .f01 0 ∧
          PortUnwind Φ k v .f10 0 (L (.p 4)) (P 3) none a3 a br τ μ) ∨
      (br = none ∧ a = Function.update a3 v false ∧ τ = L (.p 4) ∧
          μ.val (L (.p 4)) = L (.p 4) ∧ μ.val (L (.m 3)) = L (.p 3) ∧ qAll))
    (hbit : BitInv Φ k a br none τ μ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    ModActiveStepRes (.forallVar v s0 s1 body) caller ret emb a_in a br τ w μ hne hneq := by
  set μ' := blockingMove μ hne hneq
  set lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k := fun z => .inl (.mod (emb z))
  set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
  set B : ModV body → QBFV Φ k := fun z => lift (.inr (.inl z))
  set P : Fin 4 → PortV → QBFV Φ k := fun i pv => lift (.inr (.inr (i, pv)))
  have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
  rcases hph with
    ⟨rfl, rfl, rfl, hp3, hm3, hqAll⟩ |
    ⟨hp3, hm3, hqB, hq0, hq1, hq2, hpa⟩ |
    ⟨rfl, rfl, hm3, hp3, hp4, hqB, hq0, hq1, hq2, hretP⟩ |
    ⟨hm3, hp4, hqB, hq0, hq1, hq2, hpu⟩ |
    ⟨rfl, rfl, rfl, hp4, hm3, hqAll⟩
  · -- S3.1: τ = L (.p 3)
    have hmem := h1.1; rw [E.hpref (.inl (.p 3))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((((rfl | hp0') | rfl) | hp1') | rfl) | hp2') | rfl) | hp3')
    · exfalso; exact not_swants_of_before hk
        (l1 := [P 1 .out] ++ padBlock Φ k 0) (l2 := padBlock Φ k 1) (l3 := padBlock Φ k 2)
        (by rw [E.hpref (.inl .o1), match_symm hrest.2.2.2]; simp [modPref, L, P, lift, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 2))]; simp [modPref, L, lift]) hm2 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exfalso; exact not_swants_of_first hk (tl := [L (.p 3)] ++ padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 3)), hm3]; simp [modPref, L, lift]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
    · obtain ⟨hpa', hfr⟩ := modQuiet_enter (.port v .f10 0) (caller := L (.p 3)) (ret := L (.p 4))
        (fun u1 u2 h => by have := hinj h; cases this; rfl) (fun u h => by cases hinj h) hqAll.2.2.2.2 hp3 hne hneq
      have hfrL : ∀ x : ForallV, x ≠ .p 3 → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr (L x) (fun h => hx (by have := hinj h; cases this; rfl)) (fun u h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr (B z) (fun h => by cases hinj h) (fun u h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun u h => hi (by have := hinj h; cases this; rfl))
      exact Or.inl ⟨none, μ.val (P 3 .ent),
        ⟨by rw [hfrL .ent (by decide), hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de (by decide), hrest.1], by rw [hfrL .mbt (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide), hrest.2.2.1], by rw [hfrL .mb1 (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide), hm0], by rw [hfrL (.m 1) (by decide), hm1],
           by rw [hfrL (.m 2) (by decide), hm2], a1, a, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq, by rw [hfrL (.m 3) (by decide), hm3],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqAll.1),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hqAll.2.1),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hqAll.2.2.1),
             portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hqAll.2.2.2.1), hpa'⟩)⟩)))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl (.p 3)) (by injection h with h; injection h))
          (fun pv h => hu (.inr (.inr (3, pv))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (fun _ h => by cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 3 hp3' h2
  · -- S3.2: PortActive f10
    rcases modActive_step_port hk (modEmb_forallPort3 E) hbr_nb hacc hpad hpa hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, hout, hmk⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
      exact Or.inl ⟨br', τ',
        ⟨by rw [hfrL .ent, hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de, hrest.1], by rw [hfrL .mbt, hrest.2.1],
           by rw [hfrL .mb0, hrest.2.2.1], by rw [hfrL .mb1, hrest.2.2.2]⟩,
           by rw [hfrL (.m 0), hm0], by rw [hfrL (.m 1), hm1], by rw [hfrL (.m 2), hm2],
           a1, a3, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inl ⟨by rw [hfrL (.p 3), hp3], by rw [hfrL (.m 3), hm3],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hq2), hpa'⟩)⟩)))⟩,
        hbit', fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (3, pv)))), hfr_root⟩
    · have hp4_m3 : μ.val (L (.p 4)) = L (.m 3) := match_symm hm3
      have hfr : ∀ z : QBFV Φ k, z ≠ P 3 .out → z ≠ L (.p 4) → z ≠ L (.m 3) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hout hne hneq h1' h2' (by rw [hp4_m3]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .p 4 → x ≠ .m 3 → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => by cases hinj h)
          (fun h => h1' (by have := hinj h; cases this; rfl)) (fun h => h2' (by have := hinj h; cases this; rfl))
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
        fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => hi (by have := hinj h; cases this; rfl))
          (fun h => by cases hinj h) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L (.m 3),
        ⟨by rw [hfrL .ent (by decide) (by decide), hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de (by decide) (by decide), hrest.1],
           by rw [hfrL .mbt (by decide) (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide) (by decide), hrest.2.2.1],
           by rw [hfrL .mb1 (by decide) (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide) (by decide), hm0],
           by rw [hfrL (.m 1) (by decide) (by decide), hm1],
           by rw [hfrL (.m 2) (by decide) (by decide), hm2], a1, a3, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
             by change μ'.val (L (.m 3)) = L (.m 3); rw [← hp4_m3]; exact blockingMove_apply_old μ hout hne hneq (by rw [hp4_m3]; exact fun h => by cases hinj h),
             by rw [hfrL (.p 3) (by decide) (by decide), hp3], blockingMove_apply_right μ hne hneq,
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hq2),
             hmk μ' (blockingMove_apply_left μ hne hneq) (fun pv hpv => hfr _
               (fun h => hpv (by have := hinj h; cases this; rfl))
               (fun h => by cases hinj h) (fun h => by cases hinj h))⟩))⟩)))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inr (.inr (3, .out))) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 4)) (by injection h with h; injection h))
          (fun h => hu (.inl (.m 3)) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
  · -- S3.3: τ = L (.m 3)
    have hmem := h1.1; rw [E.hpref (.inl (.m 3))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change (w = L (.p 4) ∨ w = L (.p 3)) ∨ w ∈ padBlock Φ k 0 at hmem
    rcases hmem with ((rfl | rfl) | hp0')
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L (.m 3)] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2)
        (by rw [E.hpref (.inl (.p 4)), hp4]; simp [modPref, L, P, lift, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ L (.m 3) → z ≠ L (.p 3) → z ≠ P 3 .ent → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hm3 hne hneq h1' h2' (by rw [hp3]; exact h3')
      have hfrL : ∀ x : ForallV, x ≠ .m 3 → x ≠ .p 3 → μ'.val (L x) = μ.val (L x) :=
        fun x h1' h2' => hfr (L x) (fun h => h1' (by have := hinj h; cases this; rfl))
          (fun h => h2' (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) :=
        fun z => hfr (B z) (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr (P i pv) (fun h => by cases hinj h) (fun h => by cases hinj h)
          (fun h => hi (by have := hinj h; cases this; rfl))
      have hent_sing := blockingMove_apply_old μ hm3 hne hneq (by rw [hp3]; exact fun h => by cases hinj h)
      rw [hp3] at hent_sing
      exact Or.inl ⟨none, P 3 .ent,
        ⟨by rw [hfrL .ent (by decide) (by decide), hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de (by decide) (by decide), hrest.1],
           by rw [hfrL .mbt (by decide) (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide) (by decide), hrest.2.2.1],
           by rw [hfrL .mb1 (by decide) (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide) (by decide), hm0],
           by rw [hfrL (.m 1) (by decide) (by decide), hm1],
           by rw [hfrL (.m 2) (by decide) (by decide), hm2], a1, a3, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
             by rw [hfrL (.p 4) (by decide) (by decide), hp4],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hq2),
             modReturned_startUnwind (.port v .f10 0) hretP hent_sing (fun pv hpv => hfr _
               (fun h => by cases hinj h) (fun h => by cases hinj h)
               (fun h => hpv (by have := hinj h; cases this; rfl)))⟩)))⟩)))⟩,
        ⟨fun _ => rfl, fun v' idx => by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v' idx⟩,
        fun u hu => hfr _ (fun h => hu (.inl (.m 3)) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 3)) (by injection h with h; injection h))
          (fun h => hu (.inr (.inr (3, .ent))) (by injection h with h; injection h)),
        fun r => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
  · -- S3.4: PortUnwind f10
    rcases modUnwind_step hk (.port v .f10 0) (modEmb_forallPort3 E) hbr_nb hacc hpad hpu hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpu', hbit', hfr_mod, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms_f, hq3', hp4_sing, hbit', hfr_z⟩
    · have hfrL : ∀ x : ForallV, μ'.val (L x) = μ.val (L x) := fun x => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_mod _ (fun pv h => by cases E.hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_mod _ (fun pv' h => hi (by have := E.hinj h; cases this; rfl))
      exact Or.inl ⟨br', τ',
        ⟨by rw [hfrL .ent, hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de, hrest.1], by rw [hfrL .mbt, hrest.2.1],
           by rw [hfrL .mb0, hrest.2.2.1], by rw [hfrL .mb1, hrest.2.2.2]⟩,
           by rw [hfrL (.m 0), hm0], by rw [hfrL (.m 1), hm1], by rw [hfrL (.m 2), hm2],
           a1, a3, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL (.m 3), hm3], by rw [hfrL (.p 4), hp4],
             modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
             portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
             portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
             portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hq2), hpu'⟩)))⟩)))⟩,
        hbit', fun u hu => hfr_mod u (fun pv => hu (.inr (.inr (3, pv)))), hfr_root⟩
    · exfalso; exact not_swants_of_before hk
        (l1 := [L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1)
        (l2 := padBlock Φ k 2) (l3 := padBlock Φ k 3)
        (by rw [E.hpref (.inl (.p 3)), match_symm hm3]; simp [modPref, ModV.ent, L, lift, List.append_assoc]) h2
    · have hfrL : ∀ x : ForallV, x ≠ .p 4 → μ'.val (L x) = μ.val (L x) :=
        fun x hx => hfr_z (L x) (fun pv h => by cases hinj h) (fun h => hx (by have := hinj h; cases this; rfl))
      have hfrB : ∀ z, μ'.val (B z) = μ.val (B z) := fun z => hfr_z (B z) (fun pv h => by cases hinj h) (fun h => by cases hinj h)
      have hfrP : ∀ i : Fin 4, i ≠ 3 → ∀ pv, μ'.val (P i pv) = μ.val (P i pv) :=
        fun i hi pv => hfr_z (P i pv) (fun pv' h => hi (by have := hinj h; cases this; rfl)) (fun h => by cases hinj h)
      exact Or.inl ⟨none, L (.p 4),
        ⟨by rw [hfrL .ent (by decide), hent], hain,
         Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by rw [hfrL .de (by decide), hrest.1], by rw [hfrL .mbt (by decide), hrest.2.1],
           by rw [hfrL .mb0 (by decide), hrest.2.2.1], by rw [hfrL .mb1 (by decide), hrest.2.2.2]⟩,
           by rw [hfrL (.m 0) (by decide), hm0], by rw [hfrL (.m 1) (by decide), hm1],
           by rw [hfrL (.m 2) (by decide), hm2], a1, a3, hms1, ha1v, hms3, ha3v,
           Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hms_f, rfl, hp4_sing, by rw [hfrL (.m 3) (by decide), hm3],
             ⟨modQuietDiv_congr body hfrB (modQuietDiv_change_τ body hqB),
              portQuietDiv_congr (hfrP 0 (by decide)) (portQuietDiv_change_τ hq0),
              portQuietDiv_congr (hfrP 1 (by decide)) (portQuietDiv_change_τ hq1),
              portQuietDiv_congr (hfrP 2 (by decide)) (portQuietDiv_change_τ hq2), hq3'⟩⟩)))⟩)))⟩,
        hbit',
        fun u hu => hfr_z _ (fun pv h => hu (.inr (.inr (3, pv))) (by injection h with h; injection h))
          (fun h => hu (.inl (.p 4)) (by injection h with h; injection h)),
        fun r => hfr_z _ (fun _ h => by cases h) (by intro h; cases h)⟩
  · -- S3.5: τ = L (.p 4) -> returns to ret.
    have hmem := h1.1; rw [E.hpref (.inl (.p 4))] at hmem
    simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0') | rfl) | hp1') | rfl) | hp2')
    · exfalso; exact portRest_out_not_swants_ret hk (by simpa [modPref] using E.hpref (.inr (.inr (3, .out)))) hqAll.2.2.2.2 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by rw [E.hpref (.inl (.m 3))]; simp [modPref, L, lift]) hm3 h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
    · exact Or.inr ⟨rfl, rfl, rfl, hp4, fun μ₁ hret1 hfr1 =>
        ⟨⟨hain, a1, a3, hms1, hms3, rfl⟩, by simp,
         by rw [hfr1 (.inl .ent) (by intro h; cases h), hent], hret1,
         by rw [hfr1 (.inl (.m 0)) (by intro h; cases h), hm0],
         by rw [hfr1 (.inl (.m 1)) (by intro h; cases h), hm1],
         by rw [hfr1 (.inl (.m 2)) (by intro h; cases h), hm2],
         by rw [hfr1 (.inl (.m 3)) (by intro h; cases h), hm3],
         by rw [hfr1 (.inl .de) (by intro h; cases h), hrest.1],
         by rw [hfr1 (.inl .mbt) (by intro h; cases h), hrest.2.1],
         by rw [hfr1 (.inl .mb0) (by intro h; cases h), hrest.2.2.1],
         by rw [hfr1 (.inl .mb1) (by intro h; cases h), hrest.2.2.2],
         modQuietDiv_congr body (fun z => hfr1 (.inr (.inl z)) (by intro h; cases h)) (modQuietDiv_change_τ body hqAll.1),
         portRestState_congr (fun pv => hfr1 (.inr (.inr (0, pv))) (by intro h; cases h)) hqAll.2.1,
         portRestState_congr (fun pv => hfr1 (.inr (.inr (1, pv))) (by intro h; cases h)) hqAll.2.2.1,
         portRestState_congr (fun pv => hfr1 (.inr (.inr (2, pv))) (by intro h; cases h)) hqAll.2.2.2.1,
         portRestState_congr (fun pv => hfr1 (.inr (.inr (3, pv))) (by intro h; cases h)) hqAll.2.2.2.2⟩⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2

/-- Step lemma for `ModActive` when `div = none` and `br` is not `.inOnly`/`.cOnly`. -/
theorem modActive_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (M : Prog Φ.qprefix.length)
    {caller ret : QBFV Φ k} {emb : ModV M → ModV (compileProg Φ)}
    (E : ModEmb Φ k M caller ret emb)
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)}
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ) (hpad : PadsPaired Φ k μ)
    (hma : ModActive Φ k M caller ret (fun z => .inl (.mod (emb z))) none a_in a br τ μ)
    (hbit : BitInv Φ k a br none τ μ)
    (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    let μ' := blockingMove μ hne hneq
    let lift := fun z => (.inl (.mod (emb z)) : QBFV Φ k)
    (∃ (br' : Option (BitReq Φ)) (τ' : QBFV Φ k),
      ModActive Φ k M caller ret lift none a_in a br' τ' μ' ∧
      BitInv Φ k a br' none τ' μ' ∧
      (∀ u : ModV (compileProg Φ), (∀ z : ModV M, u ≠ emb z) → μ'.val (.inl (.mod u)) = μ.val (.inl (.mod u))) ∧
      (∀ r : RootV, μ'.val (.inl (.root r)) = μ.val (.inl (.root r)))) ∨
    (br = none ∧ τ = lift (ModV.out M) ∧ w = ret ∧ μ.val (lift (ModV.out M)) = lift (ModV.out M) ∧
      (∀ μ₁ : Matching (QBFV Φ k), μ₁.val (lift (ModV.out M)) = ret →
        (∀ u, u ≠ ModV.out M → μ₁.val (lift u) = μ.val (lift u)) →
        ModReturned Φ k M caller ret lift a_in a μ₁)) := by
  intro μ' lift
  cases M with
  | noop => exact Or.inr (modActive_step_noop hk E hpad hma h1 h2)
  | fail => exact Or.inl (modActive_step_fail hk E hpad hma hbit h1 h2 hne hneq)
  | port v kind slot =>
    have hf : findPort (compileProg Φ) v kind slot = some emb := E.hport v kind slot id (by simp [findPort])
    rcases portActive_step hk hf (fun pv => E.hpref pv) hbr_nb hacc hpad hma hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩ |
      ⟨rfl, rfl, rfl, hms, hout, hent, hde, hqs, hxin, hhc, htin, htq⟩
    · exact Or.inl ⟨br', τ', hpa', hbit', hfr_mod, hfr_root⟩
    · exact Or.inr ⟨rfl, rfl, rfl, hout, fun μ₁ h1' h2' =>
        ⟨by cases kind <;> exact hms, by rw [h2' PortV.ent (by intro h; cases h), hent], h1',
         by rw [h2' PortV.d (by intro h; cases h), hde], by rw [h2' PortV.q (by intro h; cases h), hqs],
         by rw [h2' PortV.x (by intro h; cases h), hxin], by rw [h2' PortV.h (by intro h; cases h), hhc],
         sinkRest_congr (fun s => h2' (PortV.tin s) (by intro h; cases h)) htin,
         sinkRest_congr (fun s => h2' (PortV.tq s) (by intro h; cases h)) htq⟩⟩
  | seq2 m0 m1 =>
    have ih0 : ModActiveStepHyp hk m0 := fun E' _ _ _ hbr' _ _ _ hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq' =>
      modActive_step hk m0 E' hbr' hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq'
    have ih1 : ModActiveStepHyp hk m1 := fun E' _ _ _ hbr' _ _ _ hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq' =>
      modActive_step hk m1 E' hbr' hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq'
    rcases hma with ⟨hent, h14 | h14 | h14 | h14 | h58 | h58 | h58 | h58 | h9⟩
    · exact modActive_step_seq2_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inl h14.2) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inl h14)) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inl h14.2))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inr h14))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inl h58.2) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inl h58)) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inl h58.2))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inr h58))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_seq2_part3 hk E hpad hent h9.2 h1 h2 hne hneq
  | choice m0 m1 =>
    have ih0 : ModActiveStepHyp hk m0 := fun E' _ _ _ hbr' _ _ _ hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq' =>
      modActive_step hk m0 E' hbr' hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq'
    have ih1 : ModActiveStepHyp hk m1 := fun E' _ _ _ hbr' _ _ _ hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq' =>
      modActive_step hk m1 E' hbr' hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq'
    rcases hma with ⟨hent, h14 | h14 | h14 | h14 | h58 | h58 | h58 | h58⟩
    · exact modActive_step_choice_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inl h14.2) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inl h14)) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inl h14.2))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part1 hk ih0 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inr h14))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inl h58) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inl h58.2)) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inl h58))) hbit hw_ne h1 h2 hne hneq
    · exact modActive_step_choice_part2 hk ih1 E hbr_nb hacc hpad hent (Or.inr (Or.inr (Or.inr h58.2))) hbit hw_ne h1 h2 hne hneq
  | forallVar v s0 s1 body =>
    have ihB : ModActiveStepHyp hk body := fun E' _ _ _ hbr' _ _ _ hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq' =>
      modActive_step hk body E' hbr' hacc' hpad' hma' hbit' hw' h1' h2' hne' hneq'
    set L : ForallV → QBFV Φ k := fun f => lift (.inl f)
    have hinj : Function.Injective lift := fun u1 u2 h => E.hinj (by injection h with h; injection h)
    rcases hma with ⟨hent, hain, h0 | hs0 | hs1 | hs2 | hs3⟩
    · -- Entry at p 0 -> Stage 0 at L .di
      rcases h0 with ⟨_, rfl, rfl, rfl, hp0, hrest, hm0, hm1, hm2, hm3, hqAll⟩
      have hmem := h1.1; rw [E.hpref (.inl (.p 0))] at hmem
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((rfl | hp0') | rfl) | hp1') | rfl) | hp2')
      · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [L (.p 0)] ++ padBlock Φ k 1)
          (by rw [E.hpref (.inl .ent), hent]; simp [modPref, L, lift, List.append_assoc]) h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0' h2
      · exfalso; exact not_swants_of_first hk (tl := [L (.p 0)] ++ padBlock Φ k 0)
          (by rw [E.hpref (.inl (.m 0)), hm0]; simp [modPref, L, lift]) h2
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1' h2
      · obtain ⟨hfrL, hq', hbit', hfm, hfr⟩ := forallDispStage_mk E hqAll hbit hne hneq (.p 0) .de .di rfl rfl hp0 hrest.1
        have hdi_sing := blockingMove_apply_old μ hp0 hne hneq (by rw [hrest.1]; exact fun h => by cases hinj h)
        rw [hrest.1] at hdi_sing
        exact Or.inl ⟨none, L .di,
          ⟨by rw [hfrL .ent (by decide) (by decide) (by decide), hent], hain,
           Or.inr (Or.inl ⟨by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1],
             by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
             by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3],
             ⟨hain, hq'.2.2.2.1, hq'.2.2.2.2,
              Or.inl ⟨by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0],
                blockingMove_apply_right μ hne hneq,
                Or.inl ⟨rfl, rfl, rfl, rfl, hdi_sing,
                  by rw [hfrL .mbt (by decide) (by decide) (by decide), hrest.2.1],
                  by rw [hfrL .mb0 (by decide) (by decide) (by decide), hrest.2.2.1],
                  by rw [hfrL .mb1 (by decide) (by decide) (by decide), hrest.2.2.2], hq'⟩⟩⟩⟩)⟩,
          hbit', hfm, hfr⟩
      · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2' h2
    · -- Stage 0
      rcases hs0 with ⟨hm1, hm2, hm3, hstg⟩
      rcases forallDispStage_step hk ihB E (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          hbr_nb hacc hpad ⟨fun _ => hm1, fun h => by cases h⟩ hstg hbit hw_ne h1 h2 hne hneq with
        ⟨br', τ', hstg', hbit', hfrL, hfm, hfr⟩ |
        ⟨hrest', hm0', hp1', hms1, ha1v, hqB', hq0', hq1', hq2', hq3', hbit', hfrL, hfm, hfr⟩
      · exact Or.inl ⟨br', τ',
          ⟨by rw [hfrL .ent (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hent], hain,
           Or.inr (Or.inl ⟨by rw [hfrL (.m 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1],
             by rw [hfrL (.m 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm2],
             by rw [hfrL (.m 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm3],
             hstg'⟩)⟩, hbit', hfm, hfr⟩
      · exact Or.inl ⟨none, L (.p 1),
          ⟨by rw [hfrL .ent (by decide) (by decide) (by decide), hent], hain,
           Or.inr (Or.inr (Or.inl ⟨hrest', hm0',
             by rw [hfrL (.m 2) (by decide) (by decide) (by decide), hm2],
             by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3],
             a, hms1, ha1v, Or.inl ⟨rfl, rfl, rfl, rfl, hp1',
               by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1],
               ⟨hqB', hq0', hq1', hq2', hq3'⟩⟩⟩))⟩, hbit', hfm, hfr⟩
    · -- Stage 1
      rcases hs1 with ⟨hrest, hm0, hm2, hm3, a1, hms1, ha1v, hp1 | hp2 | hp3 | hp4 | hp5⟩
      · exact modActive_step_forall_s1 hk E hbr_nb hacc hpad hent hain hrest hm0 hm2 hm3 hms1 ha1v (Or.inl hp1.2) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s1 hk E hbr_nb hacc hpad hent hain hrest hm0 hm2 hm3 hms1 ha1v (Or.inr (Or.inl hp2)) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s1 hk E hbr_nb hacc hpad hent hain hrest hm0 hm2 hm3 hms1 ha1v (Or.inr (Or.inr (Or.inl hp3.2))) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s1 hk E hbr_nb hacc hpad hent hain hrest hm0 hm2 hm3 hms1 ha1v (Or.inr (Or.inr (Or.inr (Or.inl hp4)))) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s1 hk E hbr_nb hacc hpad hent hain hrest hm0 hm2 hm3 hms1 ha1v (Or.inr (Or.inr (Or.inr (Or.inr hp5.2)))) hbit hw_ne h1 h2 hne hneq
    · -- Stage 2
      rcases hs2 with ⟨hm0, hm1, hm3, a1, hms1, ha1v, hstg⟩
      rcases forallDispStage_step hk ihB E (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          hbr_nb hacc hpad ⟨fun h => (by cases h), fun _ => hm0⟩ hstg hbit hw_ne h1 h2 hne hneq with
        ⟨br', τ', hstg', hbit', hfrL, hfm, hfr⟩ |
        ⟨hrest', hm2', hp3', hms3, ha3v, hqB', hq0', hq1', hq2', hq3', hbit', hfrL, hfm, hfr⟩
      · exact Or.inl ⟨br', τ',
          ⟨by rw [hfrL .ent (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hent], hain,
           Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfrL (.m 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm0],
             by rw [hfrL (.m 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1],
             by rw [hfrL (.m 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm3],
             a1, hms1, ha1v, hstg'⟩)))⟩, hbit', hfm, hfr⟩
      · exact Or.inl ⟨none, L (.p 3),
          ⟨by rw [hfrL .ent (by decide) (by decide) (by decide), hent], hain,
           Or.inr (Or.inr (Or.inr (Or.inr ⟨hrest',
             by rw [hfrL (.m 0) (by decide) (by decide) (by decide), hm0],
             by rw [hfrL (.m 1) (by decide) (by decide) (by decide), hm1], hm2',
             a1, a, hms1, ha1v, hms3, ha3v, Or.inl ⟨rfl, rfl, rfl, rfl, hp3',
               by rw [hfrL (.m 3) (by decide) (by decide) (by decide), hm3],
               ⟨hqB', hq0', hq1', hq2', hq3'⟩⟩⟩)))⟩, hbit', hfm, hfr⟩
    · -- Stage 3
      rcases hs3 with ⟨hrest, hm0, hm1, hm2, a1, a3, hms1, ha1v, hms3, ha3v, hp1 | hp2 | hp3 | hp4 | hp5⟩
      · exact modActive_step_forall_s3 hk E hbr_nb hacc hpad hent hain hrest hm0 hm1 hm2 hms1 ha1v hms3 ha3v (Or.inl hp1.2) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s3 hk E hbr_nb hacc hpad hent hain hrest hm0 hm1 hm2 hms1 ha1v hms3 ha3v (Or.inr (Or.inl hp2)) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s3 hk E hbr_nb hacc hpad hent hain hrest hm0 hm1 hm2 hms1 ha1v hms3 ha3v (Or.inr (Or.inr (Or.inl hp3.2))) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s3 hk E hbr_nb hacc hpad hent hain hrest hm0 hm1 hm2 hms1 ha1v hms3 ha3v (Or.inr (Or.inr (Or.inr (Or.inl hp4)))) hbit hw_ne h1 h2 hne hneq
      · exact modActive_step_forall_s3 hk E hbr_nb hacc hpad hent hain hrest hm0 hm1 hm2 hms1 ha1v hms3 ha3v (Or.inr (Or.inr (Or.inr (Or.inr hp5.2)))) hbit hw_ne h1 h2 hne hneq

/-- Step lemma at the root (`div = none` and `br` is not `.inOnly`/`.cOnly`). -/
theorem root_step {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ w : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hinv : InvAt Φ k a br none τ μ)
    (hbr_nb : ∀ req, br = some req → req.mode = .both)
    (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hτ : μ.val τ = τ) (hw_ne : μ.val w ≠ w)
    (h1 : SWants Φ hk μ τ w) (h2 : SWants Φ hk μ w τ)
    (hne : τ ≠ w) (hneq : μ.val τ ≠ w) :
    Inv Φ k (blockingMove μ hne hneq) := by
  set μ' := blockingMove μ hne hneq
  set M := compileProg Φ
  set L : ModV M → QBFV Φ k := fun z => .inl (.mod z)
  set R : RootV → QBFV Φ k := fun r => .inl (.root r)
  rcases hinv with ⟨hpad, hroot, hbit⟩
  have hpad' : PadsPaired Φ k μ' := padsPaired_blockingMove hk hpad hτ hne hneq h2
  rcases hroot with
    ⟨_, rfl, rfl, hsrc, hmr, hfin, hq⟩ |
    ⟨_, rfl, rfl, hfin0, hmr, hrr, hq, a0, hms⟩ |
    ⟨_, rfl, rfl, hrr, hmr, hfin, hq, a0, hms⟩ |
    ⟨_, rfl, rfl, hmr, hsrc, hrr, hfin, a0, hret⟩ |
    ⟨hsrc, hmr, hfin, a0, hma⟩ |
    ⟨hmr, hrr, hfin, a0, hmu⟩
  · -- Phase 1: R_Start (τ = R .src)
    have hmem := h1.1; change w ∈ rootPref Φ k .src at hmem
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((rfl | hp0) | rfl) | hp1)
    · exfalso; exact not_swants_of_first hk (tl := [R .src] ++ padBlock Φ k 0)
        (by change rootPref Φ k .mr = _; rw [hmr]; simp [rootPref, R]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · obtain ⟨hma', hfr⟩ := modQuiet_enter M (caller := R .src) (ret := R .rr)
        (fun _ _ h => by injection h with h; injection h) (fun _ h => by cases h) hq hsrc hne hneq
      refine ⟨a, none, none, μ.val (L (ModV.ent M)), hpad',
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨blockingMove_apply_left μ hne hneq,
          by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h), hmr],
          by rw [hfr _ (by intro h; cases h) (fun _ h => by cases h), hfin],
          a, hma'⟩)))),
        ⟨fun _ => rfl, fun v idx => by
          rw [hfr _ (by intro h; cases h) (fun _ h => by cases h)]; exact hbit.2 v idx⟩⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
  · -- Phase 2: R_Fin (τ = R .fin0)
    have hmem := h1.1; change w ∈ rootPref Φ k .fin0 at hmem
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hp0
    · exfalso; exact not_swants_of_first hk (tl := padBlock Φ k 0 ++ [R .fin0] ++ padBlock Φ k 1)
        (by change rootPref Φ k .fin = _; rw [match_symm hrr]; simp [rootPref, R, List.append_assoc]) h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  · -- Phase 3: R_AfterRet (τ = R .rr)
    have hmem := h1.1; change w ∈ rootPref Φ k .rr at hmem
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((((rfl | hp0) | rfl) | hp1) | rfl) | hp2)
    · exfalso; exact modQuiet_out_not_swants_ret hk M (modEmb_compileProg Φ k) hq h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
    · exfalso; exact not_swants_of_second hk (tl := padBlock Φ k 0)
        (by change rootPref Φ k .mr = _; simp [rootPref]) hmr h2
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 1 hp1 h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ R .rr → z ≠ R .fin → z ≠ R .fin0 → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hrr hne hneq h1' h2' (by rw [hfin]; exact h3')
      refine ⟨a, none, none, R .fin0, hpad',
        Or.inr (Or.inl ⟨rfl, rfl, rfl,
          by rw [← hfin]; exact blockingMove_apply_old μ hrr hne hneq (by rw [hfin]; intro h; cases h),
          by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hmr],
          blockingMove_apply_left μ hne hneq,
          modQuietDiv_congr M (fun u => hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))
            (modQuietDiv_change_τ M hq),
          a0, hms⟩),
        ⟨fun _ => rfl, fun v idx => by
          rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 2 hp2 h2
  · -- Phase 4: R_Handover (τ = R .mr)
    have hmem := h1.1; change w ∈ rootPref Φ k .mr at hmem
    simp only [rootPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl) | hp0)
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [R .mr] ++ padBlock Φ k 1 ++ [R .fin] ++ padBlock Φ k 2)
        (by change rootPref Φ k .rr = _; rw [hrr]; simp [rootPref, R, List.append_assoc]) h2
    · have hfr : ∀ z : QBFV Φ k, z ≠ R .mr → z ≠ R .src → z ≠ L (ModV.ent M) → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hmr hne hneq h1' h2' (by rw [hsrc]; exact h3')
      have hent : μ'.val (L (ModV.ent M)) = L (ModV.ent M) := by
        have hs : μ.val (R .src) = L (ModV.ent M) := hsrc
        rw [← hs]; exact blockingMove_apply_old μ hmr hne hneq (by rw [hs]; intro h; cases h)
      refine ⟨a, none, none, L (ModV.ent M), hpad',
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨blockingMove_apply_left μ hne hneq,
          by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrr],
          by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hfin],
          a0, modReturned_startUnwind M hret hent (fun u hu => hfr _ (by intro h; cases h)
            (by intro h; cases h) (fun h => hu (by injection h with h; injection h)))⟩)))),
        ⟨fun _ => rfl, fun v idx => by
          rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩⟩
    · exfalso; exact not_swants_of_mem_padBlock hk hpad 0 hp0 h2
  · -- Phase 5: R_InTop (ModActive M)
    rcases modActive_step hk M (modEmb_compileProg Φ k) hbr_nb hacc hpad hma hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hma', hbit', _, hfr_root⟩ | ⟨rfl, rfl, rfl, hout_sing, hmk⟩
    · exact ⟨a, br', none, τ', hpad',
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hfr_root .src, hsrc],
          by rw [hfr_root .mr, hmr], by rw [hfr_root .fin, hfin], a0, hma'⟩)))), hbit'⟩
    · have hrr_mr : μ.val (R .rr) = R .mr := match_symm hmr
      have hfr : ∀ z : QBFV Φ k, z ≠ L (ModV.out M) → z ≠ R .rr → z ≠ R .mr → μ'.val z = μ.val z :=
        fun z h1' h2' h3' => blockingMove_apply_other' μ hout_sing hne hneq h1' h2' (by rw [hrr_mr]; exact h3')
      refine ⟨a, none, none, R .mr, hpad',
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl,
          by dsimp only; change μ'.val (R .mr) = R .mr; rw [← hrr_mr]; exact blockingMove_apply_old μ hout_sing hne hneq (by rw [hrr_mr]; intro h; cases h),
          by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hsrc],
          blockingMove_apply_right μ hne hneq,
          by rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hfin],
          a0, hmk μ' (blockingMove_apply_left μ hne hneq) (fun u hu => hfr _
            (fun h => hu (by injection h with h; injection h)) (by intro h; cases h) (by intro h; cases h))⟩))),
        ⟨fun _ => rfl, fun v idx => by
          rw [hfr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hbit.2 v idx⟩⟩
  · -- Phase 6: R_UnwindTop (ModUnwind M)
    rcases modUnwind_step hk M (modEmb_compileProg Φ k) hbr_nb hacc hpad hmu hbit hw_ne h1 h2 hne hneq with
      ⟨br', τ', hmu', hbit', _, hfr_root⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, hms, hq', hrr_sing, hbit', hfr_z⟩
    · exact ⟨a, br', none, τ', hpad',
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hfr_root .mr, hmr],
          by rw [hfr_root .rr, hrr], by rw [hfr_root .fin, hfin], a0, hmu'⟩)))), hbit'⟩
    · exfalso; exact not_swants_of_first hk
        (tl := padBlock Φ k 0 ++ [L (ModV.ent M)] ++ padBlock Φ k 1)
        (by change rootPref Φ k .src = _; rw [match_symm hmr]; simp [rootPref, L, M, List.append_assoc]) h2
    · exact ⟨a, none, none, R .rr, hpad',
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hrr_sing,
          by rw [hfr_z _ (fun _ h => by cases h) (by intro h; cases h), hmr],
          by rw [hfr_z _ (fun _ h => by cases h) (by intro h; cases h), hfin],
          hq', a0, hms⟩)), hbit'⟩

end Roommates.Convergence.ReachQBF
