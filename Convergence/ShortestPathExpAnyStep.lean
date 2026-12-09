import Convergence.ShortestPathExpAnyCfg

/-
Step classification for `Convergence.ShortestPathExpAny`: defines `StepOrDead` and proves
`stepOrDead_all`, showing that every `k`-blocking step from a `Cfg m` matching either
stays in `Cfg m` with `cfgPhi` increasing by at most `1` or enters `NoKStableReachable`.
Used by `Convergence.ShortestPathExpAny`.
-/
namespace Roommates.Convergence.ShortestPathExpAny

open Roommates Roommates.Convergence

/-- Every `k`-blocking step from a canonical configuration `c` either lands in a canonical
configuration `c'` with `cfgPhi c' ≤ cfgPhi c + 1`, or cannot reach any `k`-stable matching. -/
def StepOrDead {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (c : Cfg m) : Prop :=
  ∀ (μ μ' : Matching (AnyV m k)),
    Matches hm hk μ c →
    KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ' →
    (∃ c' : Cfg m, Matches hm hk μ' c' ∧ cfgPhi c' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk μ'

/-- Reduction of `StepOrDead` to checking every `b ∈ (coreHL τ).2` that beats its current mate. -/
theorem stepOrDead_elim {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c : Cfg m}
    (h : ∀ (μ : Matching (AnyV m k)), Matches hm hk μ c →
      ∀ (b : Core m) (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
          μ (.inl (cfgTok m hm c)) (.inl b)),
        b ∈ (coreHL m hm (cfgTok m hm c)).2 →
        beatsHL m hm b (cfgTok m hm c) (cfgCore m hm c b) →
        (∃ c' : Cfg m,
          Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
          cfgPhi c' ≤ cfgPhi c + 1) ∨
        NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1)) :
    StepOrDead hm hk c := by
  intro μ μ' hM hstep
  have htok : CoreSingle μ (cfgTok m hm c) := hM.coreSingle
  obtain ⟨b, mb, _, _, hL, hmb, hbeat, hμ', _, _, _⟩ := step_token_elim hM.2.1 htok hstep
  have hmb_eq : mb = cfgCore m hm c b := Sum.inl.inj (hmb.symm.trans (hM.2.2 b))
  subst hmb_eq
  have hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl b) :=
    kBlockingPair_token_mk hM.1 ((htok _).mpr rfl) (hM.2.2 b) hL hbeat
  have hmove : μ' = blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1 := by
    subst hμ'; rfl
  rw [hmove]
  exact h μ hM b hb hL hbeat

/-- Any move from a canonical configuration `c` into a trap trigger `Td` is immediately dead. -/
theorem step_trap {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c : Cfg m} {μ : Matching (AnyV m k)} {i : Fin m} {t : TrapId}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl (.trap i t .td))) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, .inl (cfgTok m hm c), .inl (.trap i t .td), hb, rfl⟩
  obtain ⟨b', mb', _, _, _, hmb', _, hμ', hacc', hp', htok'⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have htd : μ.val (.inl (.trap i t .td)) = .inl (.trap i t .ta) := hM.2.2 (.trap i t .td)
  have hbm_eval : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.trap i t .ta)) = .inl (.trap i t .ta) := by
    have hτ : μ.val (.inl (cfgTok m hm c)) = .inl (cfgTok m hm c) := (hM.coreSingle _).mpr rfl
    have hne_ta : Core.trap i t .ta ≠ cfgTok m hm c := by
      intro h; have := cfgCore_tok m hm c; rw [← h] at this; simp [cfgCore, trapCore] at this
    unfold blockingMove blockingMoveFun
    simp [hne_ta, hτ, htd]
  have hmb_eq : mb' = .trap i t .ta := ((htok' (.trap i t .ta)).mp hbm_eval).symm
  subst hmb_eq
  exact noKStableReachable_of_deadTrap hacc' hp' htok' ⟨i, t, Or.inl htok'⟩

/-- Canonical transition helper for a general step `c → c'`. -/
theorem step_cfg {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} {μ : Matching (AnyV m k)} {b : Core m}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl b))
    (old : Core m) (hfb : cfgCore m hm c b = old)
    (hnext : ∀ x : Core m, cfgCore m hm c' x =
      if x = cfgTok m hm c then b else if x = b then cfgTok m hm c
      else if x = old then x else cfgCore m hm c x)
    (hphi : cfgPhi c' ≤ cfgPhi c + 1) :
    (∃ c'' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c'' ∧
      cfgPhi c'' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
  Or.inl ⟨c', matches_of_blockingMove hM hb (cfgCore_tok m hm c) (fun x => by
    unfold coreMove; rw [hfb]; exact hnext x), hphi⟩

/-- Canonical transition helper for a single-bit local step `c → c'`. -/
theorem step_local {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} {μ : Matching (AnyV m k)} {i : Fin m}
    (st st' : BitSt) (t b old : LocalNode)
    (hM : Matches hm hk μ c)
    (htok : cfgTok m hm c = localToCore i t)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl (localToCore i b)))
    (hi1 : cfgBit c i = st) (hi2 : cfgBit c' i = st')
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hfb : bitLocal m i st b = localToCore i old)
    (hloc : ∀ u : LocalNode, bitLocal m i st' u =
      if u = t then localToCore i b else if u = b then localToCore i t
      else if u = old then localToCore i u else bitLocal m i st u)
    (hphi : cfgPhi c' ≤ cfgPhi c + 1) :
    (∃ c'' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c'' ∧
      cfgPhi c'' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  left; refine ⟨c', ?_, hphi⟩
  refine matches_of_blockingMove hM hb (cfgCore_tok m hm c) ?_
  rw [htok]
  exact coreMove_local hm c c' i t b old hdrv htop hother
    (by rw [hi1]; exact hfb) (fun u => by rw [hi1, hi2]; exact hloc u)

/-- Helper to prove `bitLocal` updates on a single bit. -/
theorem local_upd {m : ℕ} {i : Fin m} {st st' : BitSt} {t b old : LocalNode}
    (h1 : ∀ bn : BitNode, bitCore m i st' bn =
      if (.inl bn : LocalNode) = t then localToCore i b
      else if (.inl bn : LocalNode) = b then localToCore i t
      else if (.inl bn : LocalNode) = old then .bit i bn
      else bitCore m i st bn)
    (h2 : ∀ (s : SplitId) (fl : Bool), spltAt m i s (bitSpltMode st' s) fl =
      if (.inr (s, fl) : LocalNode) = t then localToCore i b
      else if (.inr (s, fl) : LocalNode) = b then localToCore i t
      else if (.inr (s, fl) : LocalNode) = old then .splt i s fl
      else spltAt m i s (bitSpltMode st s) fl) :
    ∀ u : LocalNode, bitLocal m i st' u =
      if u = t then localToCore i b
      else if u = b then localToCore i t
      else if u = old then localToCore i u
      else bitLocal m i st u := by
  rintro (bn | ⟨s, fl⟩)
  · exact h1 bn
  · exact h2 s fl

/-- Helper: evaluate a `blockingMove` at a core vertex `x` given the old partner of `b`. -/
theorem blockingMove_core {m k : ℕ} {μ : Matching (AnyV m k)} {τ b old x : Core m}
    {hne : (.inl τ : AnyV m k) ≠ .inl b} {hnm : μ.val (.inl τ) ≠ .inl b}
    (hτ : μ.val (.inl τ) = .inl τ) (hmb : μ.val (.inl b) = .inl old) :
    (blockingMove μ hne hnm).val (.inl x) =
      if x = τ then .inl b
      else if x = b then .inl τ
      else if x = old then .inl x
      else μ.val (.inl x) := by
  unfold blockingMove blockingMoveFun
  by_cases h1 : x = τ
  · subst h1; simp
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · by_cases h3 : x = old
      · subst h3
        have hmt : (.inl x : AnyV m k) ≠ μ.val (.inl τ) := by rw [hτ]; simp [h1]
        simp [h1, h2, hmt, hmb]
      · have hmt : (.inl x : AnyV m k) ≠ μ.val (.inl τ) := by rw [hτ]; simp [h1]
        have hmb' : (.inl x : AnyV m k) ≠ μ.val (.inl b) := by rw [hmb]; simp [h3]
        simp [h1, h2, hmt, hmb', h3]

/-- When `sb(i, s)` is single, its trap is intact, and `splitDst` cannot be beaten by `sb(i, s)`,
no `k`-stable matching is reachable (1 step to `DeadTrap`). -/
theorem dead_sb_blocked {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {i : Fin m} {s : SplitId}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ)
    (htok : CoreSingle μ (.splt i s true))
    (htrap : μ.val (.inl (.trap i s.toTrap .td)) = .inl (.trap i s.toTrap .ta))
    (hno : ∀ old : Core m, μ.val (.inl (splitDst m i s)) = .inl old →
      ¬ beatsHL m hm (splitDst m i s) (.splt i s true) old) :
    NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_all_steps hacc hp htok (by simp) ?_
  intro μ' hst
  obtain ⟨b, mb, _, _, hL, hmb, hbeat, rfl, hacc', hp', htok'⟩ := step_token_elim hp htok hst
  simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact False.elim (hno mb hmb hbeat)
  · have hta : mb = .trap i s.toTrap .ta := Sum.inl.inj (hmb.symm.trans htrap)
    subst hta
    exact noKStableReachable_of_deadTrap hacc' hp' htok' ⟨i, s.toTrap, Or.inl htok'⟩

/-- Moving `(sa, src)` from a single `splitSrc` into a paired `sa-sb` splitter whose `splitDst`
cannot be beaten by `sb` is dead (1 step to `dead_sb_blocked`). -/
theorem step_splt_blocked {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c : Cfg m} {μ : Matching (AnyV m k)} {i : Fin m} {s : SplitId}
    (hM : Matches hm hk μ c)
    (htok : cfgTok m hm c = splitSrc m i s)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl (.splt i s false)))
    (hsab : cfgCore m hm c (.splt i s false) = .splt i s true)
    (hne_dst : splitDst m i s ≠ splitSrc m i s)
    (hne_dst_sa : splitDst m i s ≠ .splt i s false)
    (hne_dst_sb : splitDst m i s ≠ .splt i s true)
    (hno : ¬ beatsHL m hm (splitDst m i s) (.splt i s true) (cfgCore m hm c (splitDst m i s))) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, .inl (cfgTok m hm c), .inl (.splt i s false), hb, rfl⟩
  obtain ⟨_, mb', _, _, _, _, _, hμ', hacc', hp', htok'⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have hτ : μ.val (.inl (cfgTok m hm c)) = .inl (cfgTok m hm c) := (hM.coreSingle _).mpr rfl
  have hmb : μ.val (.inl (.splt i s false)) = .inl (.splt i s true) := by rw [hM.2.2, hsab]
  have hsb_self : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.splt i s true)) = .inl (.splt i s true) := by
    rw [blockingMove_core hτ hmb]
    have hne1 : Core.splt i s true ≠ cfgTok m hm c := by rw [htok]; cases s <;> simp [splitSrc]
    simp [hne1]
  have hmb_eq : mb' = .splt i s true := ((htok' (.splt i s true)).mp hsb_self).symm
  subst hmb_eq
  refine dead_sb_blocked hacc' hp' htok' ?_ ?_
  · rw [blockingMove_core hτ hmb]
    have h1 : Core.trap i s.toTrap .td ≠ cfgTok m hm c := by rw [htok]; cases s <;> simp [splitSrc]
    simp [h1, hM.2.2, cfgCore, trapCore]
  · intro old hold
    rw [blockingMove_core hτ hmb, htok] at hold
    simp only [hne_dst, hne_dst_sa, hne_dst_sb, ↓reduceIte, hM.2.2] at hold
    have heq : old = cfgCore m hm c (splitDst m i s) := Sum.inl.inj hold.symm
    subst heq; exact hno

/-- Dead lookahead for `Fin0_P1` and `FinP1` wrong move `(p1_i, sa(i, p1))`:
`sb(i, p1)` single either traps at `Td(i, p1)` or moves to `s1_i -> r0_i -> sa(i, r0) -> sb(i, r0)`
where `prevV i` is already matched to `sb(i, r1) ∈ H(prevV i)` (3 steps to `DeadTrap`). -/
theorem dead_finP1_wrong {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {i : Fin m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ)
    (htok : CoreSingle μ (.splt i .p1 true))
    (hs1 : μ.val (.inl (.bit i .s1)) = .inl (.bit i .r0))
    (hr0 : μ.val (.inl (.splt i .r0 false)) = .inl (.splt i .r0 true))
    (hc1 : μ.val (.inl (.bit i .c1)) = .inl (.bit i .c2))
    (hpV : μ.val (.inl (prevV m i)) = .inl (.splt i .r1 true))
    (htp1 : μ.val (.inl (.trap i .p1 .td)) = .inl (.trap i .p1 .ta))
    (htr0 : μ.val (.inl (.trap i .r0 .td)) = .inl (.trap i .r0 .ta)) :
    NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_all_steps hacc hp htok (by simp) ?_
  intro μ1 hst1
  obtain ⟨b1, mb1, hne1, hnm1, hL1, hmb1, hbeat1, rfl, hacc1, hp1, htok1⟩ :=
    step_token_elim hp htok hst1
  simp only [coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL1
  rcases hL1 with rfl | rfl
  · have h1 : mb1 = .bit i .r0 := Sum.inl.inj (hmb1.symm.trans hs1)
    subst h1
    have hτ0 : μ.val (.inl (.splt i .p1 true)) = .inl (.splt i .p1 true) := (htok _).mpr rfl
    refine noKStableReachable_of_all_steps hacc1 hp1 htok1 (by simp) ?_
    intro μ2 hst2
    obtain ⟨b2, mb2, hne2, hnm2, hL2, hmb2, hbeat2, rfl, hacc2, hp2, htok2⟩ :=
      step_token_elim hp1 htok1 hst2
    simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL2
    rcases hL2 with rfl | rfl
    · rw [blockingMove_core hτ0 hmb1] at hmb2
      simp only [reduceCtorEq, Core.bit.injEq, and_false, ↓reduceIte, hc1] at hmb2
      have h2 : mb2 = .bit i .c2 := Sum.inl.inj hmb2.symm
      subst h2
      -- `c1` matched to `c2`, `r0` is `H[1]` of `c1`, `c2` is `L[0]` of `c1`: `beatsHL` is false.
      simp [beatsHL, coreHL] at hbeat2
    · rw [blockingMove_core hτ0 hmb1] at hmb2
      simp only [reduceCtorEq, Core.splt.injEq, and_false, ↓reduceIte, hr0] at hmb2
      have h2 : mb2 = .splt i .r0 true := Sum.inl.inj hmb2.symm
      subst h2
      have hτ1 : (blockingMove μ hne1 hnm1).val (.inl (.bit i .r0)) = .inl (.bit i .r0) :=
        (htok1 _).mpr rfl
      have hmb2' : (blockingMove μ hne1 hnm1).val (.inl (.splt i .r0 false)) =
          .inl (.splt i .r0 true) := by
        rw [blockingMove_core hτ0 hmb1]; simp [hr0]
      refine dead_sb_blocked hacc2 hp2 htok2 ?_ ?_
      · rw [blockingMove_core hτ1 hmb2', blockingMove_core hτ0 hmb1]; simp [SplitId.toTrap, htr0]
      · intro old hold
        have hdst : splitDst m i .r0 = prevV m i := rfl
        rw [hdst] at hold ⊢
        have hne_pV_r0 : prevV m i ≠ .bit i .r0 := by
          unfold prevV; split_ifs with h0
          · simp
          · intro h; injection h with h1; have := congrArg Fin.val h1; dsimp at this; omega
        have hne_pV_s1 : prevV m i ≠ .bit i .s1 := by
          unfold prevV; split_ifs with h0
          · simp
          · intro h; injection h with h1; have := congrArg Fin.val h1; dsimp at this; omega
        have hne_pV_sa : prevV m i ≠ .splt i .r0 false := by unfold prevV; split_ifs <;> simp
        have hne_pV_sb : prevV m i ≠ .splt i .r0 true := by unfold prevV; split_ifs <;> simp
        have hne_pV_p1 : prevV m i ≠ .splt i .p1 true := by unfold prevV; split_ifs <;> simp
        rw [blockingMove_core hτ1 hmb2'] at hold
        simp only [hne_pV_r0, hne_pV_sa, hne_pV_sb, ↓reduceIte] at hold
        rw [blockingMove_core hτ0 hmb1] at hold
        simp only [hne_pV_p1, hne_pV_s1, hne_pV_r0, ↓reduceIte, hpV] at hold
        have hold_eq : old = .splt i .r1 true := Sum.inl.inj hold.symm
        subst hold_eq
        -- `sb(i, r1)` is in `H(prevV i)`, so `sb(i, r0)` does not beat it
        unfold prevV
        split_ifs with h0
        · simp [beatsHL, coreHL]
        · have hlt : (⟨i.val - 1, by omega⟩ : Fin m).val + 1 < m := by dsimp; omega
          have hi_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, hlt⟩ : Fin m) = i :=
            Fin.ext (by dsimp; omega)
          simp only [beatsHL, coreHL, hlt, ↓reduceDIte, hi_eq]
          rintro ⟨_, h1 | ⟨h2, _⟩⟩
          · simp at h1
          · simp at h2
  · have h1 : mb1 = .trap i .p1 .ta := Sum.inl.inj (hmb1.symm.trans htp1)
    subst h1
    exact noKStableReachable_of_deadTrap hacc1 hp1 htok1 ⟨i, .p1, Or.inl htok1⟩

/-- Helper lemmas for `upperVal` potential arithmetic. -/
private theorem foldl_add_shift {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem upperVal_congr {m : ℕ} {b₁ b₂ : Fin m → Bool} {lo : ℕ}
    (h : ∀ j : Fin m, lo ≤ j.val → b₁ j = b₂ j) :
    upperVal b₁ lo = upperVal b₂ lo := by
  unfold upperVal
  congr 1
  apply List.filter_congr
  intro j _
  by_cases hle : lo ≤ j.val
  · simp [hle, h j hle]
  · simp [hle]

theorem upperVal_ge_m {m : ℕ} (b : Fin m → Bool) {lo : ℕ} (hlo : m ≤ lo) :
    upperVal b lo = 0 := by
  unfold upperVal
  have hempty : (List.finRange m).filter (fun j => decide (lo ≤ j.val) && b j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _; have := j.isLt; simp [show ¬ lo ≤ j.val by omega]
  rw [hempty]; rfl

theorem upperVal_split {m : ℕ} (b : Fin m → Bool) (p : Fin m) :
    upperVal b p.val = upperVal b (p.val + 1) + if b p then 2 ^ p.val else 0 := by
  unfold upperVal
  have hgen : ∀ l : List (Fin m), l.Nodup →
      (l.filter (fun j => decide (p.val ≤ j.val) && b j)).foldl (fun acc j => acc + 2 ^ j.val) 0 =
      (l.filter (fun j => decide (p.val + 1 ≤ j.val) && b j)).foldl (fun acc j => acc + 2 ^ j.val) 0 +
      if p ∈ l ∧ b p = true then 2 ^ p.val else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      by_cases hxp : x = p
      · subst hxp
        have h1 : decide (x.val + 1 ≤ x.val) = false := by simp
        have h2 : decide (x.val ≤ x.val) = true := by simp
        cases hbx : b x
        · simp only [List.filter_cons, hbx, Bool.and_false, ↓reduceIte, Bool.false_eq_true, and_false]
          rw [ih']; simp [hnd.1]
        · simp only [List.filter_cons, h1, h2, hbx, Bool.and_self, Bool.false_and,
            List.foldl_cons, Nat.zero_add, List.mem_cons, true_or, and_self, ↓reduceIte]
          rw [foldl_add_shift, ih']
          simp [hnd.1]; omega
      · have hne : x.val ≠ p.val := fun h => hxp (Fin.ext h)
        have hiff : (p.val ≤ x.val) ↔ (p.val + 1 ≤ x.val) := by omega
        have hdec : decide (p.val ≤ x.val) = decide (p.val + 1 ≤ x.val) :=
          decide_eq_decide.mpr hiff
        have hmem : (p ∈ x :: xs) ↔ (p ∈ xs) := by simp [Ne.symm hxp]
        simp only [List.filter_cons, hdec, hmem]
        cases (decide (p.val + 1 ≤ x.val) && b x)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
        · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift _ _ (2 ^ x.val), foldl_add_shift _ _ (2 ^ x.val), ih']; omega
  have hres := hgen (List.finRange m) (List.nodup_finRange m)
  simpa [List.mem_finRange] using hres

theorem step_topFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    StepOrDead hm hk (.topFin : Cfg m) :=
  stepOrDead_elim fun _ _ _ _ hL _ => by simp [cfgTok, coreHL] at hL

theorem step_topLt {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    StepOrDead hm hk (.topLt : Cfg m) :=
  stepOrDead_elim fun μ hM b hb hL _ => by
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    subst hL
    refine step_cfg (c' := .topFin) hM hb (.top .fin0) rfl (fun x => ?_) ?_
    · rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · rfl
      · rfl
      · rfl
      · rfl
      · cases tp <;> rfl
    · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp [cfgPhi]; omega

theorem step_drv {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (wk : WaitKind) (b : Fin m → Bool) (isDu : Bool) :
    StepOrDead hm hk (.drv wk b isDu) :=
  stepOrDead_elim fun μ hM x hb hL _ => by
    cases isDu
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      refine step_cfg (c' := .drv wk b true) hM hb (.drv .du) rfl (fun y => ?_) (by simp [cfgPhi])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · cases d <;> rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      have hpu : prevU m ⟨0, hm⟩ = .drv .du := by simp [prevU]
      cases wk
      · have h1 : cfgBit (.drv .R0 b true) ⟨0, hm⟩ = .waitR0 := by simp [cfgBit, waitBitSt]
        have h2 : cfgBit (.drvFin b .saLR0) ⟨0, hm⟩ = .finSaLR0 := by simp [cfgBit, finBitSt]
        refine step_cfg (c' := .drvFin b .saLR0) hM hb (.splt ⟨0, hm⟩ .L false)
          (by dsimp only [cfgCore]; rw [h1]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases bn <;> dsimp only [bitCore, bitM1, bitM0] <;> simp [cfgTok, hpu]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R0 b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .saLR0) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt, splitSrc, splitDst] <;> simp [cfgTok]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R0 b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .saLR0) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
        · rfl
        · rfl
      · have h1 : cfgBit (.drv .R1A b true) ⟨0, hm⟩ = .waitR1A := by simp [cfgBit, waitBitSt]
        have h2 : cfgBit (.drvFin b .saLA) ⟨0, hm⟩ = .finSaLA := by simp [cfgBit, finBitSt]
        refine step_cfg (c' := .drvFin b .saLA) hM hb (.splt ⟨0, hm⟩ .L false)
          (by dsimp only [cfgCore]; rw [h1]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, hpu]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R1A b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .saLA) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt, splitSrc, splitDst] <;> simp [cfgTok]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R1A b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .saLA) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
        · rfl
        · rfl
      · have h1 : cfgBit (.drv .R1U b true) ⟨0, hm⟩ = .waitR1U := by simp [cfgBit, waitBitSt]
        have h2 : cfgBit (.drvFin b .p1) ⟨0, hm⟩ = .finP1 := by simp [cfgBit, finBitSt]
        refine step_cfg (c' := .drvFin b .p1) hM hb (.bit ⟨0, hm⟩ .p1)
          (by dsimp only [cfgCore]; rw [h1]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, hpu]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R1U b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .p1) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases s <;> cases fl <;> rfl
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have ha : cfgBit (.drv .R1U b true) j = quietSt (b j) := by simp [cfgBit, hv]
            have hb' : cfgBit (.drvFin b .p1) j = quietSt (b j) := by simp [cfgBit, hv]
            dsimp only [cfgCore]; rw [ha, hb']; rfl
        · rfl
        · rfl

theorem step_drvDone {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) (isDc : Bool) :
    StepOrDead hm hk (.drvDone b isDc) :=
  stepOrDead_elim fun μ hM x hb hL _ => by
    cases isDc
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      refine step_cfg (c' := .drvDone b true) hM hb (.drv .dc) rfl (fun y => ?_) (by simp [cfgPhi])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · cases d <;> rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      have hsplit : upperVal b 0 = upperVal b 1 + if b ⟨0, hm⟩ then 1 else 0 :=
        upperVal_split b ⟨0, hm⟩
      cases hbz : b ⟨0, hm⟩
      · have h1 : cfgBit (.drvDone b true) ⟨0, hm⟩ = .m0 := by simp [cfgBit, quietSt, hbz]
        have h2 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) ⟨0, hm⟩ = .enter0 := by simp [cfgBit]
        refine step_cfg (c' := .up0 ⟨0, hm⟩ b .enter0) hM hb (.bit ⟨0, hm⟩ .L) rfl (fun y => ?_)
          (by simp [cfgPhi, hsplit, hbz])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have h3 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) j = quietSt (b j) := by
              dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
            dsimp only [cfgCore]; rw [h3]; simp [cfgTok, cfgBit, hjz]
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases s <;> cases fl <;> rfl
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have h3 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) j = quietSt (b j) := by
              dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
            dsimp only [cfgCore]; rw [h3]; rfl
        · rfl
        · rfl
      · have h1 : cfgBit (.drvDone b true) ⟨0, hm⟩ = .m1 := by simp [cfgBit, quietSt, hbz]
        have h2 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) ⟨0, hm⟩ = .enter1 := by simp [cfgBit]
        refine step_cfg (c' := .up1 ⟨0, hm⟩ b .enter1) hM hb (.bit ⟨0, hm⟩ .L) rfl (fun y => ?_)
          (by simp [cfgPhi, hsplit, hbz])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
            cases bn <;> dsimp only [bitCore, bitM1] <;> simp [cfgTok]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have h3 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) j = quietSt (b j) := by
              dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
            dsimp only [cfgCore]; rw [h3]; simp [cfgTok, cfgBit, hjz]
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases s <;> cases fl <;> rfl
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have h3 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) j = quietSt (b j) := by
              dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
            dsimp only [cfgCore]; rw [h3]; rfl
        · rfl
        · rfl

theorem step_up1 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) (st : Up1St) :
    StepOrDead hm hk (.up1 p b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
        cfgBit (.up1 p b st₂) j = cfgBit (.up1 p b st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    cases st
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hbp : cfgBit (.up1 p b .enter1) p = .enter1 := by simp [cfgBit]
        refine step_splt_blocked (i := p) (s := .L) hM rfl hb
          (by dsimp only [cfgCore]; rw [hbp]; rfl) (by simp [splitSrc, splitDst])
          (by simp [splitDst]) (by simp [splitDst]) ?_
        dsimp only [splitDst, cfgCore]; rw [hbp]
        dsimp only [bitCore, bitM1]; simp [beatsHL, coreHL]
      · exact step_local (c' := .up1 p b .callSaP1) (i := p) .enter1 .callSaP1
          (.inl .L) (.inl .p1) (.inr (.p1, false)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .up1 p b .callS1) (i := p) .callSaP1 .callS1
        (.inr (.p1, false)) (.inr (.p1, true)) (.inl .s1) hM rfl hb
        (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hbp : cfgBit (.up1 p b .callS1) p = .callS1 := by simp [cfgBit]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hbp] at hbeat
        dsimp only [bitCore, bitM1] at hbeat; simp [beatsHL, coreHL] at hbeat
      · exact step_local (c' := .up1 p b .callC2) (i := p) .callS1 .callC2
          (.inl .s1) (.inl .c1) (.inl .c2) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      have hbp : cfgBit (.up1 p b .callC2) p = .callC2 := by simp [cfgBit]
      by_cases hp : p.val + 1 < m
      · let p1 : Fin m := ⟨p.val + 1, hp⟩
        have hne : p ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
        have hbp1 : cfgBit (.up1 p b .callC2) p1 = quietSt (b p1) := by
          dsimp only [cfgBit, p1]; rw [if_neg (by omega), if_neg (by omega)]
        have hnl : nextL m p = .bit p1 .L := by unfold nextL; rw [dif_pos hp]
        have hsplit : upperVal b (p.val + 1) = upperVal b (p.val + 1 + 1) + if b p1 then 2 ^ (p.val + 1) else 0 :=
          upperVal_split b p1
        have hphi : cfgPhi (enterCfg p1 b) ≤ cfgPhi (.up1 p b .callC2) + 1 := by
          have hpow1 : 1 ≤ 2 ^ (p.val + 1) := Nat.one_le_two_pow
          cases hbv : b p1 <;> simp only [enterCfg, hbv, cfgPhi, p1, hsplit, Bool.false_eq_true, ↓reduceIte]
          · omega
          · have hpow : 2 ^ (p.val + 1 + 1) = 2 ^ (p.val + 1) + 2 ^ (p.val + 1) := by rw [Nat.pow_succ]; omega
            omega
        refine step_cfg (c' := enterCfg p1 b) hM hb (.bit p1 .L)
          (by dsimp only [cfgCore]; rw [hbp]; exact hnl) (fun y => ?_) hphi
        have hsame : ∀ j : Fin m, j ≠ p → j ≠ p1 →
            cfgBit (enterCfg p1 b) j = cfgBit (.up1 p b .callC2) j := by
          intro j hjp hjp1
          have hv1 : j.val ≠ p.val := fun h => hjp (Fin.ext h)
          have hv2 : j.val ≠ p1.val := fun h => hjp1 (Fin.ext h)
          cases hbv : b p1 <;> dsimp only [enterCfg, cfgBit, p1] at hbv hv2 ⊢ <;>
            simp only [hbv, Bool.false_eq_true, ↓reduceIte]
          · by_cases hlt : j.val < p.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
          · by_cases hlt : j.val < p.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · cases hbv : b p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgDrv, cfgTok])
        · by_cases hjp : j = p
          · subst hjp
            have h1 : cfgBit (enterCfg p1 b) j = .call := by cases hbv : b p1 <;> simp [enterCfg, hbv, cfgBit, p1]
            dsimp only [cfgCore]; rw [h1, hbp]
            cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [cfgTok, hne]
          · by_cases hjp1 : j = p1
            · subst hjp1; dsimp only [cfgCore]; rw [hbp1]
              cases hbv : b p1
              · have h1 : cfgBit (enterCfg p1 b) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
                rw [h1]; cases bn <;> dsimp only [bitCore, bitM0, quietSt] <;> simp [cfgTok, hne.symm]
              · have h1 : cfgBit (enterCfg p1 b) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
                rw [h1]; cases bn <;> dsimp only [bitCore, bitM1, quietSt] <;> simp [cfgTok, hne.symm]
            · dsimp only [cfgCore]; rw [hsame j hjp hjp1]; simp [cfgTok, hjp, hjp1]
        · by_cases hjp : j = p
          · subst hjp
            have h1 : cfgBit (enterCfg p1 b) j = .call := by cases hbv : b p1 <;> simp [enterCfg, hbv, cfgBit, p1]
            dsimp only [cfgCore]; rw [h1, hbp]; cases s <;> cases fl <;> rfl
          · by_cases hjp1 : j = p1
            · subst hjp1; dsimp only [cfgCore]; rw [hbp1]
              cases hbv : b p1
              · have h1 : cfgBit (enterCfg p1 b) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
                rw [h1]; cases s <;> cases fl <;> rfl
              · have h1 : cfgBit (enterCfg p1 b) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
                rw [h1]; cases s <;> cases fl <;> rfl
            · dsimp only [cfgCore]; rw [hsame j hjp hjp1]; rfl
        · rfl
        · cases hbv : b p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgTop, cfgTok])
      · have hnl : nextL m p = .top .Lt := by unfold nextL; rw [dif_neg hp]
        have hpm : p.val + 1 = m := by omega
        refine step_cfg (c' := .topLt) hM hb (.top .Lt)
          (by dsimp only [cfgCore]; rw [hbp]; exact hnl) (fun y => ?_)
          (by simp only [cfgPhi, hpm]; omega)
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · rfl
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hbp]
            have h1 : cfgBit .topLt j = .call := rfl
            rw [h1]; cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [cfgTok]
          · have hlt : j.val < p.val := by have := Fin.val_ne_of_ne hjp; omega
            have h1 : cfgBit (.up1 p b .callC2) j = .call := by simp [cfgBit, hlt]
            dsimp only [cfgCore]; rw [h1]; simp [cfgBit, cfgTok, hjp]
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hbp]; cases s <;> cases fl <;> rfl
          · have hlt : j.val < p.val := by have := Fin.val_ne_of_ne hjp; omega
            have h1 : cfgBit (.up1 p b .callC2) j = .call := by simp [cfgBit, hlt]
            dsimp only [cfgCore]; rw [h1]; rfl
        · rfl
        · cases tp <;> rfl

theorem step_up0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) (st : Up0St) :
    StepOrDead hm hk (.up0 p b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
        cfgBit (.up0 p b st₂) j = cfgBit (.up0 p b st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    cases st
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .up0 p b .flipSbL) (i := p) .enter0 .flipSbL
          (.inl .L) (.inr (.L, false)) (.inr (.L, true)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · have hbp : cfgBit (.up0 p b .enter0) p = .enter0 := by simp [cfgBit]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hbp] at hbeat
        dsimp only [bitCore, bitM0] at hbeat; simp [beatsHL, coreHL] at hbeat
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .up0 p b .flipS0) (i := p) .flipSbL .flipS0
          (.inr (.L, true)) (.inl .p0) (.inl .s0) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_trap hM hb
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hbp : cfgBit (.up0 p b .flipS0) p = .flipS0 := by simp [cfgBit]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hbp] at hbeat
        dsimp only [bitCore, bitM0] at hbeat; simp [beatsHL, coreHL] at hbeat
      · exact step_local (c' := .up0 p b .flipSbS0) (i := p) .flipS0 .flipSbS0
          (.inl .s0) (.inr (.s0, false)) (.inr (.s0, true)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .up0 p b .flipR1) (i := p) .flipSbS0 .flipR1
          (.inr (.s0, true)) (.inl .p1) (.inl .r1) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_trap hM hb
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .up0 p b .flipSaS0) (i := p) .flipR1 .flipSaS0
          (.inl .r1) (.inl .s0) (.inr (.s0, false)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_local (c' := .up0 p b .flipSbR1) (i := p) .flipR1 .flipSbR1
          (.inl .r1) (.inr (.r1, false)) (.inr (.r1, true)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .up0 p b .flipP1) (i := p) .flipSaS0 .flipP1
        (.inr (.s0, false)) (.inr (.s0, true)) (.inl .p1) hM rfl hb
        (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hbp : cfgBit (.up0 p b .flipP1) p = .flipP1 := by simp [cfgBit]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hbp] at hbeat
        dsimp only [bitCore, bitM0] at hbeat; simp [beatsHL, coreHL] at hbeat
      · exact step_local (c' := .up0 p b .flipSbP1) (i := p) .flipP1 .flipSbP1
          (.inl .p1) (.inr (.p1, false)) (.inr (.p1, true)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hpow : 1 ≤ 2 ^ p.val := Nat.one_le_two_pow
        exact step_local (c' := .up0 p b .flipR0) (i := p) .flipSbP1 .flipR0
          (.inr (.p1, true)) (.inl .s1) (.inl .r0) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp only [cfgPhi]; omega)
      · exact step_trap hM hb
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hbp : cfgBit (.up0 p b .flipR0) p = .flipR0 := by simp [cfgBit]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hbp] at hbeat
        dsimp only [bitCore, bitM0] at hbeat; simp [beatsHL, coreHL] at hbeat
      · exact step_local (c' := .up0 p b .flipSbR0) (i := p) .flipR0 .flipSbR0
          (.inl .r0) (.inr (.r0, false)) (.inr (.r0, true)) hM rfl hb
          (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · by_cases hp0 : p.val = 0
        · have hpz : p = ⟨0, hm⟩ := Fin.ext hp0; subst hpz
          have hpv : prevV m ⟨0, hm⟩ = .drv .dv := by simp [prevV]
          have hbz : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) ⟨0, hm⟩ = .flipSbR0 := by simp [cfgBit]
          have hbz' : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) ⟨0, hm⟩ = .waitR0 := by
            simp [cfgBit, waitBitSt]
          have hdst : splitDst m ⟨0, hm⟩ .r0 = .drv .dv := hpv
          have huv : upperVal (Function.update b ⟨0, hm⟩ true) 1 = upperVal b 1 :=
            upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; simp at hj) _ _
          refine step_cfg (c' := .drv .R0 (Function.update b ⟨0, hm⟩ true) false) hM hb (.drv .dw)
            (by rw [hpv]; rfl) (fun y => ?_) (by simp [cfgPhi, huv])
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]; cases bn <;> rfl
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have h2 : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
              dsimp only [cfgCore]; rw [h1, h2]; rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have h2 : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
              dsimp only [cfgCore]; rw [h1, h2]; simp [cfgTok, hjz]
          · rfl
          · rfl
        · let q : Fin m := ⟨p.val - 1, by omega⟩
          have hq : q.val + 1 < m := by dsimp [q]; omega
          have hqp : p = ⟨q.val + 1, hq⟩ := Fin.ext (by dsimp [q]; omega)
          have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
          have hpv : prevV m p = .bit q .v := by unfold prevV; rw [dif_neg hp0]
          have hdst : splitDst m p .r0 = .bit q .v := hpv
          have hnr : nextR m q true = .splt p .r0 true := by
            unfold nextR; rw [dif_pos hq]; congr 1; exact hqp.symm
          have hq1 : cfgBit (.up0 p b .flipSbR0) q = .call := by
            dsimp only [cfgBit, q]; rw [if_pos (by omega)]
          have hp1 : cfgBit (.up0 p b .flipSbR0) p = .flipSbR0 := by simp [cfgBit]
          have hq2 : cfgBit (.unw q hq .R0 (Function.update b p true) .w) q = .unwW true := by
            simp [cfgBit, unwBitSt]
          have hp2 : cfgBit (.unw q hq .R0 (Function.update b p true) .w) p = .waitR0 := by
            dsimp only [cfgBit, q, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have huv : upperVal (Function.update b p true) (q.val + 2) = upperVal b (p.val + 1) := by
            have heq : q.val + 2 = p.val + 1 := by dsimp [q]; omega
            rw [heq]
            exact upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; omega) _ _
          have hphi : cfgPhi (.unw q hq .R0 (Function.update b p true) .w) ≤
              cfgPhi (.up0 p b .flipSbR0) + 1 := by
            have heq : q.val + 1 = p.val := by dsimp [q]; omega
            simp only [cfgPhi, huv, heq, ↓reduceIte]; omega
          refine step_cfg (c' := .unw q hq .R0 (Function.update b p true) .w) hM hb (.bit q .w)
            (by rw [hpv]; dsimp only [cfgCore]; rw [hq1]; rfl) (fun y => ?_) hphi
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · rfl
          · by_cases hjq : j = q
            · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
              cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [cfgTok, hnr]
            · by_cases hjp : j = p
              · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
                cases bn <;> dsimp only [bitCore, bitM1, bitM0] <;> simp [cfgTok, hne.symm]
              · have hsame : cfgBit (.unw q hq .R0 (Function.update b p true) .w) j =
                    cfgBit (.up0 p b .flipSbR0) j := by
                  have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
                  have hqv : q.val + 1 = p.val := by dsimp [q]; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg (by omega), if_neg (by omega), if_neg hvp,
                      Function.update_of_ne hjp]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq]
          · by_cases hjq : j = q
            · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hne]
            · by_cases hjp : j = p
              · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
                cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
              · have hsame : cfgBit (.unw q hq .R0 (Function.update b p true) .w) j =
                    cfgBit (.up0 p b .flipSbR0) j := by
                  have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
                  have hqv : q.val + 1 = p.val := by dsimp [q]; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg (by omega), if_neg (by omega), if_neg hvp,
                      Function.update_of_ne hjp]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjp]
          · rfl
          · rfl
      · exact step_trap hM hb
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · by_cases hp0 : p.val = 0
        · have hpz : p = ⟨0, hm⟩ := Fin.ext hp0; subst hpz
          have hpv : prevV m ⟨0, hm⟩ = .drv .dv := by simp [prevV]
          have hbz : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR1) ⟨0, hm⟩ = .flipSbR1 := by simp [cfgBit]
          have hbz' : cfgBit (.drv .R1A b false) ⟨0, hm⟩ = .waitR1A := by simp [cfgBit, waitBitSt]
          have hdst : splitDst m ⟨0, hm⟩ .r1 = .drv .dv := hpv
          refine step_cfg (c' := .drv .R1A b false) hM hb (.drv .dw)
            (by rw [hpv]; rfl) (fun y => ?_) (by simp [cfgPhi])
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]; cases bn <;> rfl
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR1) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have h2 : cfgBit (.drv .R1A b false) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg hv]
              dsimp only [cfgCore]; rw [h1, h2]; rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR1) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have h2 : cfgBit (.drv .R1A b false) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg hv]
              dsimp only [cfgCore]; rw [h1, h2]; simp [cfgTok, hjz]
          · rfl
          · rfl
        · let q : Fin m := ⟨p.val - 1, by omega⟩
          have hq : q.val + 1 < m := by dsimp [q]; omega
          have hqp : p = ⟨q.val + 1, hq⟩ := Fin.ext (by dsimp [q]; omega)
          have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
          have hpv : prevV m p = .bit q .v := by unfold prevV; rw [dif_neg hp0]
          have hdst : splitDst m p .r1 = .bit q .v := hpv
          have hnr : nextR m q false = .splt p .r1 true := by
            unfold nextR; rw [dif_pos hq]; congr 1; exact hqp.symm
          have hq1 : cfgBit (.up0 p b .flipSbR1) q = .call := by
            dsimp only [cfgBit, q]; rw [if_pos (by omega)]
          have hp1 : cfgBit (.up0 p b .flipSbR1) p = .flipSbR1 := by simp [cfgBit]
          have hq2 : cfgBit (.unw q hq .R1A b .w) q = .unwW false := by
            simp [cfgBit, unwBitSt]
          have hp2 : cfgBit (.unw q hq .R1A b .w) p = .waitR1A := by
            dsimp only [cfgBit, q, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have hphi : cfgPhi (.unw q hq .R1A b .w) ≤ cfgPhi (.up0 p b .flipSbR1) + 1 := by
            have heq : q.val + 2 = p.val + 1 := by dsimp [q]; omega
            have hpow : 1 ≤ 2 ^ p.val := Nat.one_le_two_pow
            simp only [cfgPhi, heq, reduceCtorEq, ↓reduceIte]; omega
          refine step_cfg (c' := .unw q hq .R1A b .w) hM hb (.bit q .w)
            (by rw [hpv]; dsimp only [cfgCore]; rw [hq1]; rfl) (fun y => ?_) hphi
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · rfl
          · by_cases hjq : j = q
            · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
              cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [cfgTok, hnr]
            · by_cases hjp : j = p
              · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
                cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, hne.symm]
              · have hsame : cfgBit (.unw q hq .R1A b .w) j = cfgBit (.up0 p b .flipSbR1) j := by
                  have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
                  have hqv : q.val + 1 = p.val := by dsimp [q]; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg (by omega), if_neg (by omega), if_neg hvp]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq]
          · by_cases hjq : j = q
            · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hne]
            · by_cases hjp : j = p
              · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
                cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
              · have hsame : cfgBit (.unw q hq .R1A b .w) j = cfgBit (.up0 p b .flipSbR1) j := by
                  have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
                  have hqv : q.val + 1 = p.val := by dsimp [q]; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg (by omega), if_neg (by omega), if_neg hvp]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjp]
          · rfl
          · rfl
      · exact step_trap hM hb

/-- Wrapper applying `dead_finP1_wrong` to the wrong move `(p1_i, sa(i, p1))` from a canonical state. -/
private theorem step_finP1_dead {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c : Cfg m} {μ : Matching (AnyV m k)} {i : Fin m}
    (hM : Matches hm hk μ c)
    (htok : cfgTok m hm c = .bit i .p1)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm c)) (.inl (.splt i .p1 false)))
    (hp1_sa : cfgCore m hm c (.splt i .p1 false) = .splt i .p1 true)
    (hs1 : cfgCore m hm c (.bit i .s1) = .bit i .r0)
    (hr0 : cfgCore m hm c (.splt i .r0 false) = .splt i .r0 true)
    (hc1 : cfgCore m hm c (.bit i .c1) = .bit i .c2)
    (hpV : cfgCore m hm c (prevV m i) = .splt i .r1 true) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi c + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, .inl (cfgTok m hm c), .inl (.splt i .p1 false), hb, rfl⟩
  obtain ⟨_, mb', _, _, _, _, _, _, hacc', hp', htok'⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have hτ : μ.val (.inl (cfgTok m hm c)) = .inl (cfgTok m hm c) := (hM.coreSingle _).mpr rfl
  have hmb : μ.val (.inl (.splt i .p1 false)) = .inl (.splt i .p1 true) := by rw [hM.2.2, hp1_sa]
  have hsb_self : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.splt i .p1 true)) = .inl (.splt i .p1 true) := by
    rw [blockingMove_core hτ hmb, htok]; simp
  have hmb_eq : mb' = .splt i .p1 true := ((htok' (.splt i .p1 true)).mp hsb_self).symm
  subst hmb_eq
  have hne_pV_p1 : prevV m i ≠ .bit i .p1 := by
    unfold prevV; split_ifs
    · simp
    · intro h; injection h with h1; have := congrArg Fin.val h1; dsimp at this; omega
  have hne_pV_sa : prevV m i ≠ .splt i .p1 false := by unfold prevV; split_ifs <;> simp
  have hne_pV_sb : prevV m i ≠ .splt i .p1 true := by unfold prevV; split_ifs <;> simp
  refine dead_finP1_wrong hacc' hp' htok' ?_ ?_ ?_ ?_ ?_ ?_
  · rw [blockingMove_core hτ hmb, htok]; simp [hM.2.2, hs1]
  · rw [blockingMove_core hτ hmb, htok]; simp [hM.2.2, hr0]
  · rw [blockingMove_core hτ hmb, htok]; simp [hM.2.2, hc1]
  · rw [blockingMove_core hτ hmb, htok]
    simp only [hne_pV_p1, hne_pV_sa, hne_pV_sb, ↓reduceIte, hM.2.2, hpV]
  · rw [blockingMove_core hτ hmb, htok]; simp [hM.2.2, cfgCore, trapCore]
  · rw [blockingMove_core hτ hmb, htok]; simp [hM.2.2, cfgCore, trapCore]

theorem step_drvFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) (st : FinSt) :
    StepOrDead hm hk (.drvFin b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ ⟨0, hm⟩ →
        cfgBit (.drvFin b st₂) j = cfgBit (.drvFin b st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    have h0 : ∀ s, cfgBit (.drvFin b s) ⟨0, hm⟩ = finBitSt s := fun s => by simp [cfgBit]
    cases st
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .drvFin b .p0R0) (i := ⟨0, hm⟩) .finSaLR0 .finP0R0
        (.inr (.L, false)) (.inr (.L, true)) (.inl .p0) hM rfl hb
        (h0 .saLR0) (h0 .p0R0) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .drvFin b .sbP0R0) (i := ⟨0, hm⟩) .finP0R0 .finSbP0R0
          (.inl .p0) (.inr (.p0, false)) (.inr (.p0, true)) hM rfl hb
          (h0 .p0R0) (h0 .sbP0R0) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · dsimp only [cfgTok, finTok, cfgCore] at hbeat; rw [h0 .p0R0] at hbeat
        dsimp only [finBitSt, bitCore, bitM1] at hbeat; simp [beatsHL, coreHL] at hbeat
    · simp only [cfgTok, finTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .drvFin b .saR0) (i := ⟨0, hm⟩) .finSbP0R0 .finSaR0
          (.inr (.p0, true)) (.inl .r0) (.inr (.r0, false)) hM rfl hb
          (h0 .sbP0R0) (h0 .saR0) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · exact step_trap hM hb
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      let b' := Function.update b ⟨0, hm⟩ true
      have hdst : splitDst m ⟨0, hm⟩ .r0 = .drv .dv := by simp [splitDst, prevV]
      have h2 : cfgBit (.drvDone b' false) ⟨0, hm⟩ = .m1 := by simp [cfgBit, quietSt, b']
      have huv : upperVal b' 1 = upperVal b 1 :=
        upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; simp at hj) _ _
      have hsp : upperVal b' 0 = upperVal b' 1 + 1 := by
        simpa [b'] using upperVal_split b' ⟨0, hm⟩
      refine step_cfg (c' := .drvDone b' false) hM hb (.drv .dv)
        (by dsimp only [cfgCore]; rw [h0 .saR0]; dsimp only [finBitSt, bitSpltMode, spltAt]; exact hdst)
        (fun y => ?_) (by simp [cfgPhi, FinSt.isR0, hsp, huv])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · cases d <;> rfl
      · by_cases hjz : j = ⟨0, hm⟩
        · subst hjz; dsimp only [cfgCore]; rw [h0 .saR0, h2]; cases bn <;> rfl
        · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
          have h3 : cfgBit (.drvFin b .saR0) j = quietSt (b j) := by simp [cfgBit, hv]
          have h4 : cfgBit (.drvDone b' false) j = quietSt (b j) := by
            simp [cfgBit, b', Function.update_of_ne hjz]
          dsimp only [cfgCore]; rw [h3, h4]; rfl
      · by_cases hjz : j = ⟨0, hm⟩
        · subst hjz; dsimp only [cfgCore]; rw [h0 .saR0, h2]
          cases s <;> cases fl <;> dsimp only [finBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, finTok]
        · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
          have h3 : cfgBit (.drvFin b .saR0) j = quietSt (b j) := by simp [cfgBit, hv]
          have h4 : cfgBit (.drvDone b' false) j = quietSt (b j) := by
            simp [cfgBit, b', Function.update_of_ne hjz]
          dsimp only [cfgCore]; rw [h3, h4]; simp [cfgTok, finTok, hjz]
      · rfl
      · rfl
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .drvFin b .p0A) (i := ⟨0, hm⟩) .finSaLA .finP0A
        (.inr (.L, false)) (.inr (.L, true)) (.inl .p0) hM rfl hb
        (h0 .saLA) (h0 .p0A) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine step_splt_blocked (i := ⟨0, hm⟩) (s := .p0) hM rfl hb
          (by dsimp only [cfgCore]; rw [h0 .p0A]; rfl) (by simp [splitSrc, splitDst])
          (by simp [splitDst]) (by simp [splitDst]) ?_
        dsimp only [splitDst, cfgCore]; rw [h0 .p0A]
        dsimp only [finBitSt, bitCore, bitM0]; simp [beatsHL, coreHL]
      · exact step_local (c' := .drvFin b .saS0A) (i := ⟨0, hm⟩) .finP0A .finSaS0A
          (.inl .p0) (.inl .s0) (.inr (.s0, false)) hM rfl hb
          (h0 .p0A) (h0 .saS0A) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .drvFin b .p1) (i := ⟨0, hm⟩) .finSaS0A .finP1
        (.inr (.s0, false)) (.inr (.s0, true)) (.inl .p1) hM rfl hb
        (h0 .saS0A) (h0 .p1) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .drvFin b .saR1) (i := ⟨0, hm⟩) .finP1 .finSaR1
          (.inl .p1) (.inl .r1) (.inr (.r1, false)) hM rfl hb
          (h0 .p1) (h0 .saR1) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · refine step_finP1_dead (i := ⟨0, hm⟩) hM rfl hb
          (by dsimp only [cfgCore]; rw [h0 .p1]; rfl)
          (by dsimp only [cfgCore]; rw [h0 .p1]; rfl)
          (by dsimp only [cfgCore]; rw [h0 .p1]; rfl)
          (by dsimp only [cfgCore]; rw [h0 .p1]; rfl)
          (by simp [prevV, cfgCore, cfgDrv, FinSt.isR0, drvCore])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      let b' := Function.update b ⟨0, hm⟩ false
      have hdst : splitDst m ⟨0, hm⟩ .r1 = .drv .dv := by simp [splitDst, prevV]
      have h2 : cfgBit (.drvDone b' false) ⟨0, hm⟩ = .m0 := by simp [cfgBit, quietSt, b']
      have huv : upperVal b' 1 = upperVal b 1 :=
        upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; simp at hj) _ _
      have hsp : upperVal b' 0 = upperVal b' 1 := by
        simpa [b'] using upperVal_split b' ⟨0, hm⟩
      refine step_cfg (c' := .drvDone b' false) hM hb (.drv .dv)
        (by dsimp only [cfgCore]; rw [h0 .saR1]; dsimp only [finBitSt, bitSpltMode, spltAt]; exact hdst)
        (fun y => ?_) (by simp [cfgPhi, FinSt.isR0, hsp, huv])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · cases d <;> rfl
      · by_cases hjz : j = ⟨0, hm⟩
        · subst hjz; dsimp only [cfgCore]; rw [h0 .saR1, h2]; cases bn <;> rfl
        · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
          have h3 : cfgBit (.drvFin b .saR1) j = quietSt (b j) := by simp [cfgBit, hv]
          have h4 : cfgBit (.drvDone b' false) j = quietSt (b j) := by
            simp [cfgBit, b', Function.update_of_ne hjz]
          dsimp only [cfgCore]; rw [h3, h4]; rfl
      · by_cases hjz : j = ⟨0, hm⟩
        · subst hjz; dsimp only [cfgCore]; rw [h0 .saR1, h2]
          cases s <;> cases fl <;> dsimp only [finBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, finTok]
        · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
          have h3 : cfgBit (.drvFin b .saR1) j = quietSt (b j) := by simp [cfgBit, hv]
          have h4 : cfgBit (.drvDone b' false) j = quietSt (b j) := by
            simp [cfgBit, b', Function.update_of_ne hjz]
          dsimp only [cfgCore]; rw [h3, h4]; simp [cfgTok, finTok, hjz]
      · rfl
      · rfl

theorem step_unwFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (st : FinSt) :
    StepOrDead hm hk (.unwFin q hq b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    let p : Fin m := ⟨q.val + 1, hq⟩
    have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
    have hoth : ∀ st₁ st₂, st₂.isR0 = st₁.isR0 → ∀ (j : Fin m), j ≠ p →
        cfgBit (.unwFin q hq b st₂) j = cfgBit (.unwFin q hq b st₁) j := fun st₁ st₂ hiso j hj => by
      have hv : j.val ≠ q.val + 1 := fun h => hj (Fin.ext h)
      dsimp only [cfgBit]; by_cases h1 : j.val < q.val
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : j.val = q.val
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hiso]
        · rw [if_neg h1, if_neg h2, if_neg hv, if_neg h1, if_neg h2, if_neg hv]
    have hp : ∀ s, cfgBit (.unwFin q hq b s) p = finBitSt s := fun s => by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hpv : prevV m p = .bit q .v := by
      unfold prevV; rw [dif_neg (by dsimp [p]; omega)]
      exact congrArg (fun j => Core.bit j .v) (Fin.ext (by simp [p]))
    cases st
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .unwFin q hq b .p0R0) (i := p) .finSaLR0 .finP0R0
        (.inr (.L, false)) (.inr (.L, true)) (.inl .p0) hM rfl hb
        (hp .saLR0) (hp .p0R0) rfl rfl (hoth _ _ rfl) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unwFin q hq b .sbP0R0) (i := p) .finP0R0 .finSbP0R0
          (.inl .p0) (.inr (.p0, false)) (.inr (.p0, true)) hM rfl hb
          (hp .p0R0) (hp .sbP0R0) rfl rfl (hoth _ _ rfl) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · dsimp only [cfgTok, finTok, cfgCore] at hbeat; rw [hp .p0R0] at hbeat
        dsimp only [finBitSt, bitCore, bitM1] at hbeat; simp [beatsHL, coreHL] at hbeat
    · simp only [cfgTok, finTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unwFin q hq b .saR0) (i := p) .finSbP0R0 .finSaR0
          (.inr (.p0, true)) (.inl .r0) (.inr (.r0, false)) hM rfl hb
          (hp .sbP0R0) (hp .saR0) rfl rfl (hoth _ _ rfl) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · exact step_trap hM hb
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      let b' := Function.update b p true
      have hq1 : cfgBit (.unwFin q hq b .saR0) q = .unwHold true := by simp [cfgBit, FinSt.isR0]
      have hq2 : cfgBit (.unwDone q hq b' .v) q = .unwV := by simp [cfgBit, doneBitSt]
      have hp2 : cfgBit (.unwDone q hq b' .v) p = .m1 := by
        dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt, b', p]
      have huv : upperVal b' (q.val + 2) = upperVal b (q.val + 2) :=
        upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; dsimp [p] at hj; omega) _ _
      have hsp : upperVal b' (q.val + 1) = upperVal b' (q.val + 2) + 2 ^ (q.val + 1) := by
        simpa [p, b'] using upperVal_split b' p
      refine step_cfg (c' := .unwDone q hq b' .v) hM hb (.bit q .v)
        (by dsimp only [cfgCore]; rw [hp .saR0]; dsimp only [finBitSt, bitSpltMode, spltAt, splitDst]; exact hpv)
        (fun y => ?_) (by simp [cfgPhi, FinSt.isR0, hsp, huv])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · rfl
      · by_cases hjq : j = q
        · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
          cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, finTok]
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hp .saR0, hp2]
            cases bn <;> dsimp only [finBitSt, bitCore, bitM1] <;> simp [cfgTok, finTok, hne.symm]
          · have hsame : cfgBit (.unwDone q hq b' .v) j = cfgBit (.unwFin q hq b .saR0) j := by
              have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
              have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
              dsimp only [cfgBit]; by_cases hlt : j.val < q.val
              · rw [if_pos hlt, if_pos hlt]
              · dsimp only [b']; rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp,
                  Function.update_of_ne hjp]
            dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, finTok, hjq]
      · by_cases hjq : j = q
        · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
          cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, finTok]
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hp .saR0, hp2]
            cases s <;> cases fl <;> dsimp only [finBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, finTok, p]
          · have hsame : cfgBit (.unwDone q hq b' .v) j = cfgBit (.unwFin q hq b .saR0) j := by
              have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
              have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
              dsimp only [cfgBit]; by_cases hlt : j.val < q.val
              · rw [if_pos hlt, if_pos hlt]
              · dsimp only [b']; rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp,
                  Function.update_of_ne hjp]
            dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, finTok, hjp, p]
      · rfl
      · rfl
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .unwFin q hq b .p0A) (i := p) .finSaLA .finP0A
        (.inr (.L, false)) (.inr (.L, true)) (.inl .p0) hM rfl hb
        (hp .saLA) (hp .p0A) rfl rfl (hoth _ _ rfl) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine step_splt_blocked (i := p) (s := .p0) hM rfl hb
          (by dsimp only [cfgCore]; rw [hp .p0A]; rfl) (by simp [splitSrc, splitDst])
          (by simp [splitDst]) (by simp [splitDst]) ?_
        dsimp only [splitDst, cfgCore]; rw [hp .p0A]
        dsimp only [finBitSt, bitCore, bitM0]; simp [beatsHL, coreHL]
      · exact step_local (c' := .unwFin q hq b .saS0A) (i := p) .finP0A .finSaS0A
          (.inl .p0) (.inl .s0) (.inr (.s0, false)) hM rfl hb
          (hp .p0A) (hp .saS0A) rfl rfl (hoth _ _ rfl) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .unwFin q hq b .p1) (i := p) .finSaS0A .finP1
        (.inr (.s0, false)) (.inr (.s0, true)) (.inl .p1) hM rfl hb
        (hp .saS0A) (hp .p1) rfl rfl (hoth _ _ rfl) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi, FinSt.isR0])
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unwFin q hq b .saR1) (i := p) .finP1 .finSaR1
          (.inl .p1) (.inl .r1) (.inr (.r1, false)) hM rfl hb
          (hp .p1) (hp .saR1) rfl rfl (hoth _ _ rfl) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi, FinSt.isR0])
      · have hq1 : cfgBit (.unwFin q hq b .p1) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
        refine step_finP1_dead (i := p) hM rfl hb
          (by dsimp only [cfgCore]; rw [hp .p1]; rfl)
          (by dsimp only [cfgCore]; rw [hp .p1]; rfl)
          (by dsimp only [cfgCore]; rw [hp .p1]; rfl)
          (by dsimp only [cfgCore]; rw [hp .p1]; rfl)
          (by rw [hpv]; dsimp only [cfgCore]; rw [hq1]; dsimp only [bitCore, nextR]; rw [dif_pos hq]; rfl)
    · simp only [cfgTok, finTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      let b' := Function.update b p false
      have hq1 : cfgBit (.unwFin q hq b .saR1) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
      have hq2 : cfgBit (.unwDone q hq b' .v) q = .unwV := by simp [cfgBit, doneBitSt]
      have hp2 : cfgBit (.unwDone q hq b' .v) p = .m0 := by
        dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt, b', p]
      have huv : upperVal b' (q.val + 2) = upperVal b (q.val + 2) :=
        upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; dsimp [p] at hj; omega) _ _
      have hsp : upperVal b' (q.val + 1) = upperVal b' (q.val + 2) := by
        simpa [p, b'] using upperVal_split b' p
      refine step_cfg (c' := .unwDone q hq b' .v) hM hb (.bit q .v)
        (by dsimp only [cfgCore]; rw [hp .saR1]; dsimp only [finBitSt, bitSpltMode, spltAt, splitDst]; exact hpv)
        (fun y => ?_) (by simp [cfgPhi, FinSt.isR0, hsp, huv])
      rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
      · rfl
      · by_cases hjq : j = q
        · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
          cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, finTok]
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hp .saR1, hp2]
            cases bn <;> dsimp only [finBitSt, bitCore, bitM0] <;> simp [cfgTok, finTok, hne.symm]
          · have hsame : cfgBit (.unwDone q hq b' .v) j = cfgBit (.unwFin q hq b .saR1) j := by
              have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
              have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
              dsimp only [cfgBit]; by_cases hlt : j.val < q.val
              · rw [if_pos hlt, if_pos hlt]
              · dsimp only [b']; rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp,
                  Function.update_of_ne hjp]
            dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, finTok, hjq]
      · by_cases hjq : j = q
        · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
          cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, finTok]
        · by_cases hjp : j = p
          · subst hjp; dsimp only [cfgCore]; rw [hp .saR1, hp2]
            cases s <;> cases fl <;> dsimp only [finBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, finTok, p]
          · have hsame : cfgBit (.unwDone q hq b' .v) j = cfgBit (.unwFin q hq b .saR1) j := by
              have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
              have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
              dsimp only [cfgBit]; by_cases hlt : j.val < q.val
              · rw [if_pos hlt, if_pos hlt]
              · dsimp only [b']; rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp,
                  Function.update_of_ne hjp]
            dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, finTok, hjp, p]
      · rfl
      · rfl

theorem step_unwDone {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (st : DoneSt) :
    StepOrDead hm hk (.unwDone q hq b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
        cfgBit (.unwDone q hq b st₂) j = cfgBit (.unwDone q hq b st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    cases st
    · simp only [cfgTok, coreHL, hq, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .unwDone q hq b .r1) (i := q) .unwV .unwR1
        (.inl .v) (.inl .w) (.inl .r1) hM rfl hb
        (by simp [cfgBit, doneBitSt]) (by simp [cfgBit, doneBitSt]) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · have hq1 : cfgBit (.unwDone q hq b .r1) q = .unwR1 := by simp [cfgBit, doneBitSt]
        dsimp only [cfgTok, cfgCore] at hbeat; rw [hq1] at hbeat
        dsimp only [bitCore, bitM0] at hbeat; simp [beatsHL, coreHL] at hbeat
      · exact step_local (c' := .unwDone q hq b .sbR1) (i := q) .unwR1 .unwSbR1
          (.inl .r1) (.inr (.r1, false)) (.inr (.r1, true)) hM rfl hb
          (by simp [cfgBit, doneBitSt]) (by simp [cfgBit, doneBitSt]) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, splitDst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · by_cases hq0 : q.val = 0
        · have hqz : q = ⟨0, hm⟩ := Fin.ext hq0; subst hqz
          let b' := Function.update b ⟨0, hm⟩ false
          have hpv : prevV m ⟨0, hm⟩ = .drv .dv := by simp [prevV]
          have hdst : splitDst m ⟨0, hm⟩ .r1 = .drv .dv := hpv
          have h1 : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) ⟨0, hm⟩ = .unwSbR1 := by simp [cfgBit, doneBitSt]
          have h2 : cfgBit (.drv .R1U b' false) ⟨0, hm⟩ = .waitR1U := by simp [cfgBit, waitBitSt]
          have huv : upperVal b' 1 = upperVal b 1 :=
            upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; simp at hj) _ _
          refine step_cfg (c' := .drv .R1U b' false) hM hb (.drv .dw)
            (by rw [hpv]; rfl) (fun y => ?_) (by simp [cfgPhi, huv])
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases bn <;> rfl
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have ha : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have hb' : cfgBit (.drv .R1U b' false) j = quietSt (b j) := by
                dsimp only [cfgBit, b']; rw [if_neg hv, Function.update_of_ne hjz]
              dsimp only [cfgCore]; rw [ha, hb']; rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have ha : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) j = quietSt (b j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              have hb' : cfgBit (.drv .R1U b' false) j = quietSt (b j) := by
                dsimp only [cfgBit, b']; rw [if_neg hv, Function.update_of_ne hjz]
              dsimp only [cfgCore]; rw [ha, hb']; simp [cfgTok, hjz]
          · rfl
          · rfl
        · let q' : Fin m := ⟨q.val - 1, by omega⟩
          have hq' : q'.val + 1 < m := by dsimp [q']; omega
          have hqq' : q = ⟨q'.val + 1, hq'⟩ := Fin.ext (by dsimp [q']; omega)
          have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q'] at this; omega
          let b' := Function.update b q false
          have hpv : prevV m q = .bit q' .v := by unfold prevV; rw [dif_neg hq0]
          have hdst : splitDst m q .r1 = .bit q' .v := hpv
          have hnr : nextR m q' false = .splt q .r1 true := by
            unfold nextR; rw [dif_pos hq']; congr 1; exact hqq'.symm
          have hq'1 : cfgBit (.unwDone q hq b .sbR1) q' = .call := by
            dsimp only [cfgBit, q']; rw [if_pos (by omega)]
          have hq1 : cfgBit (.unwDone q hq b .sbR1) q = .unwSbR1 := by simp [cfgBit, doneBitSt]
          have hq'2 : cfgBit (.unw q' hq' .R1U b' .w) q' = .unwW false := by simp [cfgBit, unwBitSt]
          have hq2 : cfgBit (.unw q' hq' .R1U b' .w) q = .waitR1U := by
            dsimp only [cfgBit, q', waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have huv : upperVal b' (q'.val + 2) = upperVal b (q.val + 1) := by
            have heq : q'.val + 2 = q.val + 1 := by dsimp [q']; omega
            rw [heq]
            exact upperVal_congr fun j hj => Function.update_of_ne (fun h => by subst h; omega) _ _
          refine step_cfg (c' := .unw q' hq' .R1U b' .w) hM hb (.bit q' .w)
            (by rw [hpv]; dsimp only [cfgCore]; rw [hq'1]; rfl) (fun y => ?_)
            (by simp [cfgPhi, huv])
          rw [hpv]
          rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
          · rfl
          · by_cases hjq' : j = q'
            · subst hjq'; dsimp only [cfgCore]; rw [hq'1, hq'2]
              cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [cfgTok, hnr]
            · by_cases hjq : j = q
              · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
                cases bn <;> dsimp only [bitCore, bitM0] <;> simp [cfgTok, hne.symm]
              · have hsame : cfgBit (.unw q' hq' .R1U b' .w) j = cfgBit (.unwDone q hq b .sbR1) j := by
                  have hv1 : j.val ≠ q'.val := fun h => hjq' (Fin.ext h)
                  have hv2 : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hqv : q'.val + 1 = q.val := by dsimp [q']; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q'.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · dsimp only [b']; rw [if_neg hlt, if_neg hv1, if_neg (by omega), if_neg (by omega), if_neg hv2,
                      Function.update_of_ne hjq]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq']
          · by_cases hjq' : j = q'
            · subst hjq'; dsimp only [cfgCore]; rw [hq'1, hq'2]
              cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hne]
            · by_cases hjq : j = q
              · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
                cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [cfgTok, hdst]
              · have hsame : cfgBit (.unw q' hq' .R1U b' .w) j = cfgBit (.unwDone q hq b .sbR1) j := by
                  have hv1 : j.val ≠ q'.val := fun h => hjq' (Fin.ext h)
                  have hv2 : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                  have hqv : q'.val + 1 = q.val := by dsimp [q']; omega
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q'.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · dsimp only [b']; rw [if_neg hlt, if_neg hv1, if_neg (by omega), if_neg (by omega), if_neg hv2,
                      Function.update_of_ne hjq]
                dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq]
          · rfl
          · rfl
      · exact step_trap hM hb

/-- Dead branch from `τ = p1_p` during `unwC1a` wrong move (shared by `R1A` and `R1U`). -/
private theorem dead_unwC1a_p1 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ)
    (htok : CoreSingle μ (.bit ⟨q.val + 1, hq⟩ .p1))
    (q1 : μ.val (.inl (.bit q .p0)) = .inl (.splt q .p0 false))
    (q2 : μ.val (.inl (.splt q .p0 true)) = .inl (.bit q .r0))
    (q3 : μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1))
    (q4 : μ.val (.inl (.bit q .c1)) = .inl (.bit q .c2))
    (p1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .c1)) = .inl (.bit ⟨q.val + 1, hq⟩ .c2))
    (p2 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .u)) = .inl (nextL m ⟨q.val + 1, hq⟩))
    (p3 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .v)) = .inl (.bit ⟨q.val + 1, hq⟩ .w))
    (ql : μ.val (.inl (.bit q .u)) = .inl (.bit ⟨q.val + 1, hq⟩ .L))
    (hsaL : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .L false)) = .inl (.splt ⟨q.val + 1, hq⟩ .L true))
    (hp0 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .p0)) = .inl (.bit ⟨q.val + 1, hq⟩ .s0))
    (hsaS0 : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .s0 false)) = .inl (.splt ⟨q.val + 1, hq⟩ .s0 true))
    (hsaP1 : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .p1 false)) = .inl (.splt ⟨q.val + 1, hq⟩ .p1 true))
    (hs1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .s1)) = .inl (.bit ⟨q.val + 1, hq⟩ .r0))
    (hr1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .r1)) = .inl (.splt ⟨q.val + 1, hq⟩ .r1 false)) :
    NoKStableReachable hm hk μ := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hnl : nextL m p ≠ .bit p .p1 := by unfold nextL; split_ifs <;> simp
  have hnl_r1 : nextL m p ≠ .bit p .r1 := by unfold nextL; split_ifs <;> simp
  have hnl_sar1 : nextL m p ≠ .splt p .r1 false := by unfold nextL; split_ifs <;> simp
  have hnl_sap1 : nextL m p ≠ .splt p .p1 false := by unfold nextL; split_ifs <;> simp
  have hnl_sbp1 : nextL m p ≠ .splt p .p1 true := by unfold nextL; split_ifs <;> simp
  have hnl_s1 : nextL m p ≠ .bit p .s1 := by unfold nextL; split_ifs <;> simp
  have hnl_r0 : nextL m p ≠ .bit p .r0 := by unfold nextL; split_ifs <;> simp
  refine noKStableReachable_of_all_steps hacc hp htok (by simp) fun ν hst => ?_
  obtain ⟨b, mb, hne', hnm, hL, hmb, hbeat, rfl, hacc1, hp1, htok1⟩ :=
    step_token_elim hp htok hst
  have hτ : μ.val (.inl (.bit p .p1)) = .inl (.bit p .p1) := (htok _).mpr rfl
  simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · have hmb_eq : mb = .splt p .r1 false := Sum.inl.inj (hmb.symm.trans hr1)
    subst hmb_eq
    refine noKStableReachable_of_dead1C (q := q) (hq := hq) hacc1 hp1 htok1 ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, htok1, by simp [isAbove, p]⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [blockingMove_core hτ hmb]; simp [p, hne, q1, q2, q3, q4, p1, p2, p3, ql,
      hsaL, hp0, hsaS0, hsaP1, hs1]
  · have hmb_eq : mb = .splt p .p1 true := Sum.inl.inj (hmb.symm.trans hsaP1)
    subst hmb_eq
    refine noKStableReachable_of_all_steps hacc1 hp1 htok1 (by simp) fun ν2 hst2 => ?_
    obtain ⟨b2, mb2, hne2, hnm2, hL2, hmb2, hbeat2, rfl, hacc2, hp2, htok2⟩ :=
      step_token_elim hp1 htok1 hst2
    have hτ1 : (blockingMove μ hne' hnm).val (.inl (.splt p .p1 true)) = .inl (.splt p .p1 true) :=
      (htok1 _).mpr rfl
    simp only [coreHL, splitDst, SplitId.toTrap, List.mem_cons, List.not_mem_nil, or_false] at hL2
    rcases hL2 with rfl | rfl
    · have hs1' : (blockingMove μ hne' hnm).val (.inl (.bit p .s1)) = .inl (.bit p .r0) := by
        rw [blockingMove_core hτ hmb]; simp [p, hs1]
      have hmb2_eq : mb2 = .bit p .r0 := Sum.inl.inj (hmb2.symm.trans hs1')
      subst hmb2_eq
      refine noKStableReachable_of_dead1B (q := q) (hq := hq) hacc2 hp2 htok2 ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, htok2, by simp [isAbove, p]⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      all_goals rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hmb]
      all_goals simp [p, hne, q1, q2, q3, q4, p1, p2, p3, ql, hsaL, hp0, hsaS0]
    · exact noKStableReachable_of_deadTrap hacc2 hp2 htok2
        (deadTrap_of_step_td hacc1 htok1 hmb2 hbeat2 htok2)

/-- Dead branch from `τ = sa(p, L)` during `unwC1a` wrong move when `wk = .R1A`. -/
private theorem dead_unwC1a_r1a {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ)
    (htok : CoreSingle μ (.splt ⟨q.val + 1, hq⟩ .L false))
    (q1 : μ.val (.inl (.bit q .p0)) = .inl (.splt q .p0 false))
    (q2 : μ.val (.inl (.splt q .p0 true)) = .inl (.bit q .r0))
    (q3 : μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1))
    (q4 : μ.val (.inl (.bit q .c1)) = .inl (.bit q .c2))
    (p1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .c1)) = .inl (.bit ⟨q.val + 1, hq⟩ .c2))
    (p2 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .u)) = .inl (nextL m ⟨q.val + 1, hq⟩))
    (p3 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .v)) = .inl (.bit ⟨q.val + 1, hq⟩ .w))
    (ql : μ.val (.inl (.bit q .u)) = .inl (.bit ⟨q.val + 1, hq⟩ .L))
    (hsbL : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .L true)) = .inl (.bit ⟨q.val + 1, hq⟩ .p0))
    (hsaP0 : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .p0 false)) = .inl (.splt ⟨q.val + 1, hq⟩ .p0 true))
    (hs0 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .s0)) = .inl (.splt ⟨q.val + 1, hq⟩ .s0 false))
    (hsbS0 : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .s0 true)) = .inl (.bit ⟨q.val + 1, hq⟩ .p1))
    (hsaP1 : μ.val (.inl (.splt ⟨q.val + 1, hq⟩ .p1 false)) = .inl (.splt ⟨q.val + 1, hq⟩ .p1 true))
    (hs1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .s1)) = .inl (.bit ⟨q.val + 1, hq⟩ .r0))
    (hr1 : μ.val (.inl (.bit ⟨q.val + 1, hq⟩ .r1)) = .inl (.splt ⟨q.val + 1, hq⟩ .r1 false))
    (htdp0 : μ.val (.inl (.trap ⟨q.val + 1, hq⟩ .p0 .td)) = .inl (.trap ⟨q.val + 1, hq⟩ .p0 .ta)) :
    NoKStableReachable hm hk μ := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  refine noKStableReachable_of_all_steps hacc hp htok (by simp) fun ν1 hst1 => ?_
  obtain ⟨b1, mb1, hne1, hnm1, hL1, hmb1, hbeat1, rfl, hacc1, hp1, htok1⟩ :=
    step_token_elim hp htok hst1
  have hτ0 : μ.val (.inl (.splt p .L false)) = .inl (.splt p .L false) := (htok _).mpr rfl
  simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL1; subst hL1
  have hmb1_eq : mb1 = .bit p .p0 := Sum.inl.inj (hmb1.symm.trans hsbL)
  subst hmb1_eq
  refine noKStableReachable_of_all_steps hacc1 hp1 htok1 (by simp) fun ν2 hst2 => ?_
  obtain ⟨b2, mb2, hne2, hnm2, hL2, hmb2, hbeat2, rfl, hacc2, hp2, htok2⟩ :=
    step_token_elim hp1 htok1 hst2
  have hτ1 : (blockingMove μ hne1 hnm1).val (.inl (.bit p .p0)) = .inl (.bit p .p0) :=
    (htok1 _).mpr rfl
  simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL2
  rcases hL2 with rfl | rfl
  · have hsaP0' : (blockingMove μ hne1 hnm1).val (.inl (.splt p .p0 false)) =
        .inl (.splt p .p0 true) := by rw [blockingMove_core hτ0 hmb1]; simp [p, hsaP0]
    have hmb2_eq : mb2 = .splt p .p0 true := Sum.inl.inj (hmb2.symm.trans hsaP0')
    subst hmb2_eq
    refine dead_sb_blocked hacc2 hp2 htok2
      (by rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ0 hmb1]; simp [p, SplitId.toTrap, htdp0])
      fun old hold => ?_
    have hr0 : μ.val (.inl (.bit p .r0)) = .inl (.bit p .s1) := by
      have := μ.2 (.inl (.bit p .s1)); rwa [hs1] at this
    have hr0' : (blockingMove (blockingMove μ hne1 hnm1) hne2 hnm2).val
        (.inl (splitDst m p .p0)) = .inl (.bit p .s1) := by
      rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ0 hmb1]; simp [splitDst, hr0]
    have hold_eq : old = .bit p .s1 := Sum.inl.inj (hold.symm.trans hr0')
    subst hold_eq; simp [splitDst, beatsHL, coreHL]
  · have hs0' : (blockingMove μ hne1 hnm1).val (.inl (.bit p .s0)) =
        .inl (.splt p .s0 false) := by rw [blockingMove_core hτ0 hmb1]; simp [p, hs0]
    have hmb2_eq : mb2 = .splt p .s0 false := Sum.inl.inj (hmb2.symm.trans hs0')
    subst hmb2_eq
    refine noKStableReachable_of_all_steps hacc2 hp2 htok2 (by simp) fun ν3 hst3 => ?_
    obtain ⟨b3, mb3, hne3, hnm3, hL3, hmb3, hbeat3, rfl, hacc3, hp3, htok3⟩ :=
      step_token_elim hp2 htok2 hst3
    have hτ2 : (blockingMove (blockingMove μ hne1 hnm1) hne2 hnm2).val (.inl (.splt p .s0 false)) =
        .inl (.splt p .s0 false) := (htok2 _).mpr rfl
    simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL3; subst hL3
    have hsbS0' : (blockingMove (blockingMove μ hne1 hnm1) hne2 hnm2).val
        (.inl (.splt p .s0 true)) = .inl (.bit p .p1) := by
      rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ0 hmb1]; simp [p, hsbS0]
    have hmb3_eq : mb3 = .bit p .p1 := Sum.inl.inj (hmb3.symm.trans hsbS0')
    subst hmb3_eq
    refine dead_unwC1a_p1 (q := q) (hq := hq) hacc3 hp3 htok3
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [blockingMove_core hτ2 hmb3, blockingMove_core hτ1 hmb2, blockingMove_core hτ0 hmb1]
    all_goals simp [p, hne, q1, q2, q3, q4, p1, p2, p3, ql, hsaP1, hs1, hr1]

/-- Wrong move `(c1_q, c2_q)` from `.unw q hq wk b .c1a` is dead for all `wk`. -/
private theorem step_unwC1a_dead {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {wk : WaitKind} {b : Fin m → Bool}
    {μ : Matching (AnyV m k)}
    (hM : Matches hm hk μ (.unw q hq wk b .c1a))
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm (.unw q hq wk b .c1a))) (.inl (.bit q .c2))) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi (.unw q hq wk b .c1a) + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hqst : cfgBit (.unw q hq wk b .c1a) q = .unwC1a (wk == .R0) := by simp [cfgBit, unwBitSt]
  have hpst : cfgBit (.unw q hq wk b .c1a) p = waitBitSt wk := by
    dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, _, _, hb, rfl⟩
  obtain ⟨_, mb1, _, _, _, _, _, _, hacc1, hp1, htok1⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have hτ : μ.val (.inl (.bit q .c1)) = .inl (.bit q .c1) := (hM.coreSingle _).mpr rfl
  have hc2 : μ.val (.inl (.bit q .c2)) = .inl (.bit q .u) := by
    rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hu_self : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.bit q .u)) = .inl (.bit q .u) := by
    rw [blockingMove_core hτ hc2]; simp
  have hmb1_eq : mb1 = .bit q .u := ((htok1 (.bit q .u)).mp hu_self).symm
  subst hmb1_eq
  refine noKStableReachable_of_all_steps hacc1 hp1 htok1 (by simp) fun ν2 hst2 => ?_
  obtain ⟨b2, mb2, hne2, hnm2, hL2, hmb2, hbeat2, rfl, hacc2, hp2, htok2⟩ :=
    step_token_elim hp1 htok1 hst2
  have hτ1 : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit q .u)) =
      .inl (.bit q .u) := (htok1 _).mpr rfl
  have hnlq : nextL m q = .bit p .L := by unfold nextL; rw [dif_pos hq]
  simp only [coreHL, hnlq, List.mem_cons, List.not_mem_nil, or_false] at hL2; subst hL2
  have hq_p0 : μ.val (.inl (.bit q .p0)) = .inl (.splt q .p0 false) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hq_sbp0 : μ.val (.inl (.splt q .p0 true)) = .inl (.bit q .r0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hq_s0 : μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hp_c1 : μ.val (.inl (.bit p .c1)) = .inl (.bit p .c2) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; cases wk <;> rfl
  have hp_u : μ.val (.inl (.bit p .u)) = .inl (nextL m p) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; cases wk <;> rfl
  have hp_v : μ.val (.inl (.bit p .v)) = .inl (.bit p .w) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; cases wk <;> rfl
  cases wk
  · have hLp : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit p .L)) =
        .inl (.splt p .L false) := by
      rw [blockingMove_core hτ hc2]; simp [hne.symm, hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hmb2_eq : mb2 = .splt p .L false := Sum.inl.inj (hmb2.symm.trans hLp)
    subst hmb2_eq
    have hp_p1 : μ.val (.inl (.bit p .p1)) = .inl (.splt p .p1 false) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sbp1 : μ.val (.inl (.splt p .p1 true)) = .inl (.bit p .s1) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_r1 : μ.val (.inl (.bit p .r1)) = .inl (.bit p .s0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sas0 : μ.val (.inl (.splt p .s0 false)) = .inl (.splt p .s0 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    refine noKStableReachable_of_dead1A (q := q) (hq := hq) hacc2 hp2 htok2 ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _, htok2, by simp [isAbove, p]⟩, ?_, ?_, ?_, ?_⟩
    all_goals rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hc2]
    all_goals simp [p, hne, hne.symm, hq_p0, hq_sbp0, hq_s0, hp_c1, hp_u, hp_v, hp_p1, hp_sbp1, hp_r1, hp_sas0]
  · have hLp : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit p .L)) =
        .inl (.splt p .L false) := by
      rw [blockingMove_core hτ hc2]; simp [hne.symm, hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hmb2_eq : mb2 = .splt p .L false := Sum.inl.inj (hmb2.symm.trans hLp)
    subst hmb2_eq
    have hp_sbL : μ.val (.inl (.splt p .L true)) = .inl (.bit p .p0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sap0 : μ.val (.inl (.splt p .p0 false)) = .inl (.splt p .p0 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_s0 : μ.val (.inl (.bit p .s0)) = .inl (.splt p .s0 false) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sbs0 : μ.val (.inl (.splt p .s0 true)) = .inl (.bit p .p1) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sap1 : μ.val (.inl (.splt p .p1 false)) = .inl (.splt p .p1 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_s1 : μ.val (.inl (.bit p .s1)) = .inl (.bit p .r0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_r1 : μ.val (.inl (.bit p .r1)) = .inl (.splt p .r1 false) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_td0 : μ.val (.inl (.trap p .p0 .td)) = .inl (.trap p .p0 .ta) := by rw [hM.2.2]; rfl
    refine dead_unwC1a_r1a (q := q) (hq := hq) hacc2 hp2 htok2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hc2]
    all_goals simp [p, hne, hne.symm, hq_p0, hq_sbp0, hq_s0, hp_c1, hp_u, hp_v,
      hp_sbL, hp_sap0, hp_s0, hp_sbs0, hp_sap1, hp_s1, hp_r1, hp_td0]
  · have hLp : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit p .L)) =
        .inl (.bit p .p1) := by
      rw [blockingMove_core hτ hc2]; simp [hne.symm, hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hmb2_eq : mb2 = .bit p .p1 := Sum.inl.inj (hmb2.symm.trans hLp)
    subst hmb2_eq
    have hp_saL : μ.val (.inl (.splt p .L false)) = .inl (.splt p .L true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_p0 : μ.val (.inl (.bit p .p0)) = .inl (.bit p .s0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sas0 : μ.val (.inl (.splt p .s0 false)) = .inl (.splt p .s0 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_sap1 : μ.val (.inl (.splt p .p1 false)) = .inl (.splt p .p1 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_s1 : μ.val (.inl (.bit p .s1)) = .inl (.bit p .r0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    have hp_r1 : μ.val (.inl (.bit p .r1)) = .inl (.splt p .r1 false) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hpst]; rfl
    refine dead_unwC1a_p1 (q := q) (hq := hq) hacc2 hp2 htok2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hc2]
    all_goals simp [p, hne, hne.symm, hq_p0, hq_sbp0, hq_s0, hp_c1, hp_u, hp_v,
      hp_saL, hp_p0, hp_sas0, hp_sap1, hp_s1, hp_r1]

/-- Wrong move `(r0_q, sa(q, r0))` from `.unw q hq wk b .r0` enters `DeadTrap` or `Dead2`. -/
private theorem step_unwR0_dead {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {wk : WaitKind} {b : Fin m → Bool}
    {μ : Matching (AnyV m k)}
    (hM : Matches hm hk μ (.unw q hq wk b .r0))
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm (.unw q hq wk b .r0))) (.inl (.splt q .r0 false))) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi (.unw q hq wk b .r0) + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  have hqst : cfgBit (.unw q hq wk b .r0) q = .unwR0 (wk == .R0) := by simp [cfgBit, unwBitSt]
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, _, _, hb, rfl⟩
  obtain ⟨_, mb1, _, _, _, _, _, _, hacc1, hp1, htok1⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have hτ : μ.val (.inl (.bit q .r0)) = .inl (.bit q .r0) := (hM.coreSingle _).mpr rfl
  have hsa : μ.val (.inl (.splt q .r0 false)) = .inl (.splt q .r0 true) := by
    rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hsb_self : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.splt q .r0 true)) = .inl (.splt q .r0 true) := by
    rw [blockingMove_core hτ hsa]; simp
  have hmb1_eq : mb1 = .splt q .r0 true := ((htok1 (.splt q .r0 true)).mp hsb_self).symm
  subst hmb1_eq
  have hc1 : μ.val (.inl (.bit q .c1)) = .inl (.bit q .p0) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hs0 : μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hc2 : μ.val (.inl (.bit q .c2)) = .inl (.bit q .u) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hsap0 : μ.val (.inl (.splt q .p0 false)) = .inl (.splt q .p0 true) := by rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  refine noKStableReachable_of_dead2 (q := q) hacc1 hp1 htok1 ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, _, htok1, by simp [isAbove]⟩
  all_goals rw [blockingMove_core hτ hsa]; simp [hc1, hs0, hc2, hsap0]

/-- Wrong move `(c1_q, p0_q)` from `.unw q hq wk b .c1b` hits `dead_sb_blocked` in 1 step. -/
private theorem step_unwC1b_dead {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {wk : WaitKind} {b : Fin m → Bool}
    {μ : Matching (AnyV m k)}
    (hM : Matches hm hk μ (.unw q hq wk b .c1b))
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      μ (.inl (cfgTok m hm (.unw q hq wk b .c1b))) (.inl (.bit q .p0))) :
    (∃ c' : Cfg m,
      Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' ∧
      cfgPhi c' ≤ cfgPhi (.unw q hq wk b .c1b) + 1) ∨
    NoKStableReachable hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
  right
  have hqst : cfgBit (.unw q hq wk b .c1b) q = .unwC1b (wk == .R0) := by simp [cfgBit, unwBitSt]
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, _, _, hb, rfl⟩
  obtain ⟨_, mb1, _, _, _, _, _, _, hacc1, hp1, htok1⟩ :=
    step_token_elim hM.2.1 hM.coreSingle hstep
  have hτ : μ.val (.inl (.bit q .c1)) = .inl (.bit q .c1) := (hM.coreSingle _).mpr rfl
  have hp0 : μ.val (.inl (.bit q .p0)) = .inl (.bit q .s0) := by
    rw [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
  have hs0_self : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
      (.inl (.bit q .s0)) = .inl (.bit q .s0) := by
    rw [blockingMove_core hτ hp0]; simp
  have hmb1_eq : mb1 = .bit q .s0 := ((htok1 (.bit q .s0)).mp hs0_self).symm
  subst hmb1_eq
  refine noKStableReachable_of_all_steps hacc1 hp1 htok1 (by simp) fun ν2 hst2 => ?_
  obtain ⟨b2, mb2, hne2, hnm2, hL2, hmb2, hbeat2, rfl, hacc2, hp2, htok2⟩ :=
    step_token_elim hp1 htok1 hst2
  have hτ1 : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit q .s0)) =
      .inl (.bit q .s0) := (htok1 _).mpr rfl
  simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL2
  rcases hL2 with rfl | rfl
  · have hs1 : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val (.inl (.bit q .s1)) =
        .inl (.bit q .r0) := by
      rw [blockingMove_core hτ hp0]; simp [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
    have hmb2_eq : mb2 = .bit q .r0 := Sum.inl.inj (hmb2.symm.trans hs1)
    subst hmb2_eq; simp [beatsHL, coreHL] at hbeat2
  · have hsa : (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1).val
        (.inl (.splt q .s0 false)) = .inl (.splt q .s0 true) := by
      rw [blockingMove_core hτ hp0]; simp [hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
    have hmb2_eq : mb2 = .splt q .s0 true := Sum.inl.inj (hmb2.symm.trans hsa)
    subst hmb2_eq
    refine dead_sb_blocked hacc2 hp2 htok2
      (by rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hp0]; simp [SplitId.toTrap, hM.2.2, cfgCore, trapCore])
      fun old hold => ?_
    have hp1' : (blockingMove (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) hne2 hnm2).val
        (.inl (splitDst m q .s0)) = .inl (.bit q .L) := by
      rw [blockingMove_core hτ1 hmb2, blockingMove_core hτ hp0]
      simp [splitDst, hM.2.2]; dsimp only [cfgCore]; rw [hqst]; rfl
    have hold_eq : old = .bit q .L := Sum.inl.inj (hold.symm.trans hp1')
    subst hold_eq; simp [splitDst, beatsHL, coreHL]

theorem step_unw {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (wk : WaitKind) (b : Fin m → Bool) (st : UnwSt) :
    StepOrDead hm hk (.unw q hq wk b st) :=
  stepOrDead_elim fun μ hM x hb hL hbeat => by
    let p : Fin m := ⟨q.val + 1, hq⟩
    have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
    have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
        cfgBit (.unw q hq wk b st₂) j = cfgBit (.unw q hq wk b st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    have hqst : ∀ s, cfgBit (.unw q hq wk b s) q = unwBitSt (wk == .R0) s := fun s => by
      simp [cfgBit]
    have hpst : ∀ s, cfgBit (.unw q hq wk b s) p = waitBitSt wk := fun s => by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases st
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unw q hq wk b .s0) (i := q) (.unwW (wk == .R0)) (.unwS0 (wk == .R0))
          (.inl .w) (.inl .r1) (.inl .s0) hM rfl hb
          (hqst .w) (hqst .s0) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_trap hM hb
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unw q hq wk b .c1a) (i := q) (.unwS0 (wk == .R0)) (.unwC1a (wk == .R0))
          (.inl .s0) (.inl .s1) (.inl .c1) hM rfl hb
          (hqst .s0) (hqst .c1a) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · refine step_splt_blocked (i := q) (s := .s0) hM rfl hb
          (by dsimp only [cfgCore]; rw [hqst .s0]; rfl) (by simp [splitSrc, splitDst])
          (by simp [splitDst]) (by simp [splitDst]) ?_
        dsimp only [splitDst, cfgCore]; rw [hqst .s0]
        dsimp only [unwBitSt, bitCore, bitCall, bitM1]; simp [beatsHL, coreHL]
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_unwC1a_dead hM hb
      · exact step_local (c' := .unw q hq wk b .saP0) (i := q) (.unwC1a (wk == .R0)) (.unwSaP0 (wk == .R0))
          (.inl .c1) (.inl .p0) (.inr (.p0, false)) hM rfl hb
          (hqst .c1a) (hqst .saP0) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      exact step_local (c' := .unw q hq wk b .r0) (i := q) (.unwSaP0 (wk == .R0)) (.unwR0 (wk == .R0))
        (.inr (.p0, false)) (.inr (.p0, true)) (.inl .r0) hM rfl hb
        (hqst .saP0) (hqst .r0) rfl rfl (hoth _ _) rfl
        (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
        (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unw q hq wk b .p0) (i := q) (.unwR0 (wk == .R0)) (.unwP0 (wk == .R0))
          (.inl .r0) (.inl .c1) (.inl .p0) hM rfl hb
          (hqst .r0) (hqst .p0) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_unwR0_dead hM hb
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine step_splt_blocked (i := q) (s := .p0) hM rfl hb
          (by dsimp only [cfgCore]; rw [hqst .p0]; rfl) (by simp [splitSrc, splitDst])
          (by simp [splitDst]) (by simp [splitDst]) ?_
        dsimp only [splitDst, cfgCore]; rw [hqst .p0]
        dsimp only [unwBitSt, bitCore]; simp [beatsHL, coreHL]
      · exact step_local (c' := .unw q hq wk b .s1) (i := q) (.unwP0 (wk == .R0)) (.unwS1 (wk == .R0))
          (.inl .p0) (.inl .s0) (.inl .s1) hM rfl hb
          (hqst .p0) (hqst .s1) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unw q hq wk b .c1b) (i := q) (.unwS1 (wk == .R0)) (.unwC1b (wk == .R0))
          (.inl .s1) (.inl .r0) (.inl .c1) hM rfl hb
          (hqst .s1) (hqst .c1b) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · dsimp only [cfgTok, cfgCore] at hbeat; rw [hqst .s1] at hbeat
        dsimp only [unwBitSt, bitCore] at hbeat; simp [beatsHL, coreHL] at hbeat
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact step_local (c' := .unw q hq wk b .u) (i := q) (.unwC1b (wk == .R0)) (.unwU (wk == .R0))
          (.inl .c1) (.inl .c2) (.inl .u) hM rfl hb
          (hqst .c1b) (hqst .u) rfl rfl (hoth _ _) rfl
          (local_upd (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
          (by simp [cfgPhi])
      · exact step_unwC1b_dead hM hb
    · have hnlq : nextL m q = .bit p .L := by unfold nextL; rw [dif_pos hq]
      simp only [cfgTok, coreHL, hnlq, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      have hpu : prevU m p = .bit q .u := by
        unfold prevU; rw [dif_neg (by dsimp [p]; omega)]
        exact congrArg (fun j => Core.bit j .u) (Fin.ext (by simp [p]))
      cases wk
      · have hq2 : cfgBit (.unwFin q hq b .saLR0) q = .unwHold true := by simp [cfgBit, FinSt.isR0]
        have hp2 : cfgBit (.unwFin q hq b .saLR0) p = .finSaLR0 := by
          dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
        refine step_cfg (c' := .unwFin q hq b .saLR0) hM hb (.splt p .L false)
          (by dsimp only [cfgCore]; rw [hpst .u]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · rfl
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            cases bn <;> dsimp only [unwBitSt, bitCore, bitCall, bitM1, bitM0] <;> simp [cfgTok, hnlq, hne]
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases bn <;> dsimp only [waitBitSt, bitCore, bitM1] <;> simp [cfgTok, hpu, hne.symm]
            · have hsame : cfgBit (.unwFin q hq b .saLR0) j = cfgBit (.unw q hq .R0 b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq, hjp]
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            cases s <;> cases fl <;> dsimp only [unwBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, hne]
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases s <;> cases fl <;> dsimp only [waitBitSt, bitSpltMode, spltAt] <;> simp [cfgTok]
            · have hsame : cfgBit (.unwFin q hq b .saLR0) j = cfgBit (.unw q hq .R0 b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjp]
        · rfl
        · rfl
      · have hq2 : cfgBit (.unwFin q hq b .saLA) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
        have hp2 : cfgBit (.unwFin q hq b .saLA) p = .finSaLA := by
          dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
        refine step_cfg (c' := .unwFin q hq b .saLA) hM hb (.splt p .L false)
          (by dsimp only [cfgCore]; rw [hpst .u]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · rfl
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            (cases bn <;> dsimp only [unwBitSt, bitCore, bitCall, bitM1, bitM0] <;> simp [cfgTok, hnlq, hne]); rfl
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases bn <;> dsimp only [waitBitSt, bitCore, bitM0] <;> simp [cfgTok, hpu, hne.symm]
            · have hsame : cfgBit (.unwFin q hq b .saLA) j = cfgBit (.unw q hq .R1A b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq, hjp]
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            cases s <;> cases fl <;> dsimp only [unwBitSt, bitSpltMode, spltAt] <;> simp [cfgTok, hne]
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases s <;> cases fl <;> dsimp only [waitBitSt, bitSpltMode, spltAt] <;> simp [cfgTok]
            · have hsame : cfgBit (.unwFin q hq b .saLA) j = cfgBit (.unw q hq .R1A b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjp]
        · rfl
        · rfl
      · have hq2 : cfgBit (.unwFin q hq b .p1) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
        have hp2 : cfgBit (.unwFin q hq b .p1) p = .finP1 := by
          dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
        refine step_cfg (c' := .unwFin q hq b .p1) hM hb (.bit p .p1)
          (by dsimp only [cfgCore]; rw [hpst .u]; rfl) (fun y => ?_) (by simp [cfgPhi, FinSt.isR0])
        rcases y with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
        · rfl
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            (cases bn <;> dsimp only [unwBitSt, bitCore, bitCall, bitM1, bitM0] <;> simp [cfgTok, hnlq, hne]); rfl
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases bn <;> dsimp only [waitBitSt, bitCore, bitM0] <;> simp [cfgTok, hpu, hne.symm]
            · have hsame : cfgBit (.unwFin q hq b .p1) j = cfgBit (.unw q hq .R1U b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok, hjq, hjp]
        · by_cases hjq : j = q
          · subst hjq; dsimp only [cfgCore]; rw [hqst .u, hq2]
            cases s <;> cases fl <;> dsimp only [unwBitSt, bitSpltMode, spltAt] <;> simp [cfgTok]
          · by_cases hjp : j = p
            · subst hjp; dsimp only [cfgCore]; rw [hpst .u, hp2]
              cases s <;> cases fl <;> dsimp only [waitBitSt, bitSpltMode, spltAt] <;> simp [cfgTok]
            · have hsame : cfgBit (.unwFin q hq b .p1) j = cfgBit (.unw q hq .R1U b .u) j := by
                have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                dsimp only [cfgBit]; by_cases hlt : j.val < q.val
                · rw [if_pos hlt, if_pos hlt]
                · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
              dsimp only [cfgCore]; rw [hsame]; simp [cfgTok]
        · rfl
        · rfl

/-- Master step classification for every canonical configuration `c : Cfg m`. -/
theorem stepOrDead_all {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (c : Cfg m) :
    StepOrDead hm hk c := by
  cases c with
  | topLt => exact step_topLt hm hk
  | topFin => exact step_topFin hm hk
  | up1 p b st => exact step_up1 hm hk p b st
  | up0 p b st => exact step_up0 hm hk p b st
  | drv wk b isDu => exact step_drv hm hk wk b isDu
  | drvFin b st => exact step_drvFin hm hk b st
  | drvDone b isDc => exact step_drvDone hm hk b isDc
  | unw q hq wk b st => exact step_unw hm hk q hq wk b st
  | unwFin q hq b st => exact step_unwFin hm hk q hq b st
  | unwDone q hq b st => exact step_unwDone hm hk q hq b st

end Roommates.Convergence.ShortestPathExpAny
