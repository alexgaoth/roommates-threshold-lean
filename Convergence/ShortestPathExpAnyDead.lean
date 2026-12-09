import Convergence.ShortestPathExpAnyDefs

/-
Dead invariants for `Convergence.ShortestPathExpAny`: defines `NoKStableReachable` and
proves closure and non-reachability of any `k`-stable matching for `DeadTrap`, `Dead2`,
`Dead1A`, `Dead1B`, and `Dead1C`. Used by `Convergence.ShortestPathExpAnyCfg` and
`Convergence.ShortestPathExpAnyStep`.
-/
namespace Roommates.Convergence.ShortestPathExpAny

open Roommates Roommates.Convergence

/-- No `k`-stable matching is reachable from `μ`. -/
def NoKStableReachable {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (AnyV m k)) : Prop :=
  ∀ μ', KReachable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ' →
    ¬ IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ'

/-- Any invariant `P` closed under single-token steps that excludes `.top .fin0` as the unique
single vertex guarantees `NoKStableReachable`. -/
theorem noKStableReachable_of_inv {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    (P : Matching (AnyV m k) → Prop)
    (hstep : ∀ {μ μ' : Matching (AnyV m k)} {τ : Core m},
      IsAcceptable (anyGraph m hm k hk) μ → PadsMated μ → CoreSingle μ τ → P μ →
      KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ' → P μ')
    (hfin : ∀ {μ : Matching (AnyV m k)} {τ : Core m},
      P μ → CoreSingle μ τ → τ ≠ .top .fin0)
    {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hP : P μ) : NoKStableReachable hm hk μ := by
  intro μ' hreach
  induction hreach using Relation.ReflTransGen.head_induction_on generalizing τ with
  | refl =>
    intro hstab
    exact hfin hP htok (kStable_single_eq_fin0 hacc hp htok hstab)
  | head hst _ ih =>
    have hP' := hstep hacc hp htok hP hst
    obtain ⟨_, mb, _, _, _, _, _, _, hacc', hp', htok'⟩ := step_token_elim hp htok hst
    exact ih hacc' hp' htok' hP'

/-- Step-unrolling helper: if `τ ≠ .top .fin0` and every `k`-blocking step from `μ` leads to a
matching with `NoKStableReachable`, then `μ` itself has `NoKStableReachable`. -/
theorem noKStableReachable_of_all_steps {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hne : τ ≠ .top .fin0)
    (hall : ∀ μ', KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ' →
      NoKStableReachable hm hk μ') :
    NoKStableReachable hm hk μ := by
  intro μ' hreach
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hstab
    exact hne (kStable_single_eq_fin0 hacc hp htok hstab)
  | head hst hrest =>
    exact hall _ hst _ hrest

/-- Permanent trap-cycle predicate: the unique single vertex lies in `{Ta, Tb, Tc}` of some trap. -/
def DeadTrap {m k : ℕ} (μ : Matching (AnyV m k)) : Prop :=
  ∃ (i : Fin m) (t : TrapId),
    CoreSingle μ (.trap i t .ta) ∨ CoreSingle μ (.trap i t .tb) ∨ CoreSingle μ (.trap i t .tc)

theorem noKStableReachable_of_deadTrap {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hdt : DeadTrap μ) : NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_inv DeadTrap ?_ ?_ hacc hp htok hdt
  · intro ν ν' σ haccν hpν htokν ⟨i, t, hσ⟩ hst
    obtain ⟨b, mb, _, _, hL, hmb, hbeat, _, hacc', hp', htok'⟩ := step_token_elim hpν htokν hst
    have huniq : ∀ x : Core m, CoreSingle ν x → x = σ := fun x hx => (htokν x).mp ((hx x).mpr rfl)
    refine ⟨i, t, ?_⟩
    rcases hσ with h | h | h
    · have hσe := huniq _ h; subst hσe
      simp [coreHL] at hL; subst hL
      have hmb_ne_b : mb ≠ .trap i t .tb := fun he => by
        have := (htokν (.trap i t .tb)).mp (hmb.trans (congrArg Sum.inl he)); simp at this
      have hmem := hbeat.2
      simp [coreHL, hmb_ne_b] at hmem
      subst hmem; exact Or.inr (Or.inr htok')
    · have hσe := huniq _ h; subst hσe
      simp [coreHL] at hL; subst hL
      have hmb_ne_b : mb ≠ .trap i t .tc := fun he => by
        have := (htokν (.trap i t .tc)).mp (hmb.trans (congrArg Sum.inl he)); simp at this
      have hmem := hbeat.2
      simp [coreHL, hmb_ne_b] at hmem
      subst hmem; exact Or.inl htok'
    · have hσe := huniq _ h; subst hσe
      simp [coreHL] at hL; subst hL
      have hmb_ne_b : mb ≠ .trap i t .ta := fun he => by
        have := (htokν (.trap i t .ta)).mp (hmb.trans (congrArg Sum.inl he)); simp at this
      have hmem := hbeat.2
      simp [coreHL, hmb_ne_b] at hmem
      subst hmem; exact Or.inr (Or.inl htok')
  · intro ν σ ⟨i, t, hσ⟩ htokν
    have huniq : ∀ x : Core m, CoreSingle ν x → x = σ := fun x hx => (htokν x).mp ((hx x).mpr rfl)
    rcases hσ with h | h | h <;> (have he := huniq _ h; subst he; simp)

/-- Preservation of a core edge `(x, y)` under a single-token blocking move `(τ, b)`. -/
theorem edge_preserved_of_step {m k : ℕ}
    {μ : Matching (AnyV m k)} {τ b x y : Core m}
    {hne : (.inl τ : AnyV m k) ≠ .inl b} {hnm : μ.val (.inl τ) ≠ .inl b}
    (hxy : μ.val (.inl x) = .inl y)
    (hxτ : x ≠ τ) (hyτ : y ≠ τ) (hxb : x ≠ b) (hyb : y ≠ b) :
    (blockingMove μ hne hnm).val (.inl x) = .inl y := by
  change blockingMoveFun μ (.inl τ) (.inl b) (.inl x) = .inl y
  unfold blockingMoveFun
  have h1 : (.inl x : AnyV m k) ≠ .inl τ := fun h => hxτ (Sum.inl_injective h)
  have h2 : (.inl x : AnyV m k) ≠ .inl b := fun h => hxb (Sum.inl_injective h)
  have h3 : (.inl x : AnyV m k) ≠ μ.val (.inl τ) := by
    intro h
    have := congrArg μ.val h; rw [μ.2, hxy] at this; exact hyτ (Sum.inl_injective this)
  have h4 : (.inl x : AnyV m k) ≠ μ.val (.inl b) := by
    intro h
    have := congrArg μ.val h; rw [μ.2, hxy] at this; exact hyb (Sum.inl_injective this)
  simp [h1, h2, h3, h4, hxy]

/-- No vertex beats an `H`-neighbor in `beatsHL`. -/
theorem not_beatsHL_of_H {m : ℕ} {hm : 1 ≤ m} {a τ ma : Core m}
    (hH : ma ∈ (coreHL m hm a).1) : ¬ beatsHL m hm a τ ma := by
  intro hb
  have hnd := coreHL_nodup_disj_irr m hm a
  rcases hb.2 with rfl | ⟨hL, _⟩
  · exact hnd.2.2.2.1 hH
  · exact hnd.2.2.1 ma hH hL

/-- Matched vertices are never equal to the unique single vertex `τ`. -/
theorem ne_single_of_matched {m k : ℕ} {μ : Matching (AnyV m k)} {τ x y : Core m}
    (htok : CoreSingle μ τ) (hxy : μ.val (.inl x) = .inl y) (hne : x ≠ y) : x ≠ τ := by
  rintro rfl
  have := (htok x).mpr rfl
  rw [hxy] at this; exact hne (Sum.inl_injective this.symm)

/-- Frozen `H/L` edge preservation: if `μ(x) = y`, `x ∈ H(y)` (so `y` never leaves `x`),
and `¬ beatsHL x τ y` (so `x` never leaves `y` for `τ`), then `(x, y)` survives the step. -/
theorem edge_frozen_of_H {m : ℕ} {hm : 1 ≤ m} {k : ℕ}
    {μ : Matching (AnyV m k)} {τ b mb x y : Core m}
    {hne : (.inl τ : AnyV m k) ≠ .inl b} {hnm : μ.val (.inl τ) ≠ .inl b}
    (htok : CoreSingle μ τ) (hxy : μ.val (.inl x) = .inl y)
    (hmb : μ.val (.inl b) = .inl mb) (hbeat : beatsHL m hm b τ mb)
    (hxH : x ∈ (coreHL m hm y).1) (hnoX : ¬ beatsHL m hm x τ y) :
    (blockingMove μ hne hnm).val (.inl x) = .inl y := by
  have hxney : x ≠ y := fun h => (coreHL_nodup_disj_irr m hm y).2.2.2.1 (h ▸ hxH)
  have hyx : μ.val (.inl y) = .inl x := by have := μ.2 (.inl x); rwa [hxy] at this
  have hxτ : x ≠ τ := ne_single_of_matched htok hxy hxney
  have hyτ : y ≠ τ := ne_single_of_matched htok hyx hxney.symm
  have hxb : x ≠ b := by
    rintro rfl; exact hnoX ((Sum.inl_injective (hmb.symm.trans hxy)) ▸ hbeat)
  have hyb : y ≠ b := by
    rintro rfl; exact not_beatsHL_of_H hxH ((Sum.inl_injective (hmb.symm.trans hyx)) ▸ hbeat)
  exact edge_preserved_of_step hxy hxτ hyτ hxb hyb

/-- `isAbove q c` holds iff `c` lies strictly above bit `q` (in bit `j > q` or in `.top`). -/
def isAbove {m : ℕ} (q : Fin m) : Core m → Prop
  | .drv _ => False
  | .bit j _ => q < j
  | .splt j _ _ => q < j
  | .trap j _ _ => q < j
  | .top _ => True

private theorem not_isAbove_of_L_step {m : ℕ} {hm : 1 ≤ m} {q : Fin m} {τ b : Core m}
    (hτ : ¬ isAbove q τ) (hτu : τ ≠ .bit q .u) (hL : b ∈ (coreHL m hm τ).2) :
    ¬ isAbove q b := by
  rcases τ with d | ⟨i, bn⟩ | ⟨i, s, fl⟩ | ⟨i, t, tn⟩ | tp
  · cases d <;> simp [coreHL] at hL <;> rcases hL with rfl | rfl <;>
      simp [isAbove, Fin.le_def]
  · simp only [isAbove, not_lt] at hτ
    cases bn <;> simp [coreHL] at hL
    all_goals try (rcases hL with rfl | rfl <;> simp [isAbove, not_lt, hτ])
    · unfold nextL; split_ifs with hlt
      · have hne : i ≠ q := fun he => hτu (by rw [he])
        have : i.val < q.val := lt_of_le_of_ne hτ (fun h => hne (Fin.ext h))
        simp [Fin.lt_def]; omega
      · exfalso; have hne : i ≠ q := fun he => hτu (by rw [he])
        have : i.val < q.val := lt_of_le_of_ne hτ (fun h => hne (Fin.ext h))
        omega
    · split_ifs at hL <;> (simp at hL; subst hL; simp [isAbove, not_lt, hτ])
  · simp only [isAbove, not_lt] at hτ
    cases fl <;> simp [coreHL] at hL
    · subst hL; simp [isAbove, not_lt, hτ]
    · rcases hL with rfl | rfl
      · cases s <;> simp [splitDst, prevV, isAbove, not_lt, hτ]
        · split_ifs
          · exact not_false
          · dsimp only; simp only [Fin.lt_def]; omega
        · split_ifs
          · exact not_false
          · dsimp only; simp only [Fin.lt_def]; omega
      · simp [isAbove, not_lt, hτ]
  · simp only [isAbove, not_lt] at hτ
    cases tn <;> simp [coreHL] at hL <;> subst hL <;> simp [isAbove, not_lt, hτ]
  · simp [isAbove] at hτ

/-- Key barrier lemma: a single-token step from `τ` below/at bit `q` cannot move the token above
bit `q` as long as `τ ≠ .bit q .u` and `τ ≠ .bit q .c2`. -/
theorem not_isAbove_step {m : ℕ} {hm : 1 ≤ m} {q : Fin m} {τ b mb : Core m}
    (hτ : ¬ isAbove q τ) (hτu : τ ≠ .bit q .u) (hτc : τ ≠ .bit q .c2)
    (hL : b ∈ (coreHL m hm τ).2) (hmb_adj : mb ∈ (coreHL m hm b).1 ∨ mb ∈ (coreHL m hm b).2)
    (hbeat : beatsHL m hm b τ mb) : ¬ isAbove q mb := by
  have hb : ¬ isAbove q b := not_isAbove_of_L_step hτ hτu hL
  have hbu : b ≠ .bit q .u := by
    intro hbe; subst hbe
    have hH : τ ∈ (coreHL m hm (.bit q .u)).1 := (coreHL_symm m hm τ (.bit q .u)).mp hL
    simp [coreHL] at hH; exact hτc hH
  rcases hmb_adj with hH | hLb
  · exact absurd hbeat (not_beatsHL_of_H hH)
  · exact not_isAbove_of_L_step hb hbu hLb

/-- Permanent dead invariant `Dead2 q`: 5 mutually frozen edges on bit `q` plus `¬ isAbove q τ`. -/
def Dead2 {m k : ℕ} (q : Fin m) (μ : Matching (AnyV m k)) : Prop :=
  μ.val (.inl (.bit q .c1)) = .inl (.bit q .p0) ∧
  μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1) ∧
  μ.val (.inl (.bit q .r0)) = .inl (.splt q .r0 false) ∧
  μ.val (.inl (.bit q .c2)) = .inl (.bit q .u) ∧
  μ.val (.inl (.splt q .p0 false)) = .inl (.splt q .p0 true) ∧
  ∃ τ : Core m, CoreSingle μ τ ∧ ¬ isAbove q τ

theorem noKStableReachable_of_dead2 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hd : Dead2 q μ) : NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_inv (Dead2 q) ?_ ?_ hacc hp htok hd
  · intro ν ν' σ haccν hpν htokν ⟨e1, e2, e3, e4, e5, σ0, hσ0, hna⟩ hst
    have hσeq : σ = σ0 := (hσ0 σ).mp ((htokν σ).mpr rfl)
    subst hσeq
    obtain ⟨b, mb, hne, hnm, hL, hmb, hbeat, rfl, hacc', hp', htok'⟩ :=
      step_token_elim hpν htokν hst
    have hp0_ne : .bit q .p0 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .c1)); rwa [e1] at this) (by simp)
    have hc1_ne : .bit q .c1 ≠ σ := ne_single_of_matched htokν e1 (by simp)
    have hs1_ne : .bit q .s1 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .s0)); rwa [e2] at this) (by simp)
    have hr0_ne : .bit q .r0 ≠ σ := ne_single_of_matched htokν e3 (by simp)
    have hc2_ne : .bit q .c2 ≠ σ := ne_single_of_matched htokν e4 (by simp)
    have hu_ne : .bit q .u ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .c2)); rwa [e4] at this) (by simp)
    have hspb_ne : .splt q .p0 true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt q .p0 false)); rwa [e5] at this) (by simp)
    have hmb_ne_b : mb ≠ b := fun h => by
      have h1 := (htokν b).mp (hmb.trans (congrArg Sum.inl h))
      exact (coreHL_nodup_disj_irr m hm σ).2.2.2.2 (h1 ▸ hL)
    have hmb_adj : mb ∈ (coreHL m hm b).1 ∨ mb ∈ (coreHL m hm b).2 :=
      (core_partner_mem haccν hmb).resolve_left hmb_ne_b
    refine ⟨?_, ?_, ?_, ?_, ?_, mb, htok', not_isAbove_step hna hu_ne.symm hc2_ne.symm hL hmb_adj hbeat⟩
    · exact edge_frozen_of_H htokν e1 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hs1_ne.symm, hr0_ne.symm] at h)
    · exact edge_frozen_of_H htokν e2 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hp0_ne.symm] at h; rcases h with ⟨rfl, h2⟩; simp at h2)
    · exact edge_frozen_of_H htokν e3 hmb hbeat (by simp [coreHL, splitSrc]) (by intro h; simp [beatsHL, coreHL, hs1_ne.symm, hspb_ne.symm] at h)
    · exact edge_frozen_of_H htokν e4 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hc1_ne.symm] at h)
    · exact edge_frozen_of_H htokν e5 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hp0_ne.symm] at h)
  · intro ν σ ⟨_, _, _, _, _, σ0, hσ0, hna⟩ htokν
    have hσeq : σ = σ0 := (hσ0 σ).mp ((htokν σ).mpr rfl)
    subst hσeq; intro h; subst h; exact hna trivial

/-- Any single-token step onto a trap door `.trap i t .td` lands immediately in `DeadTrap`. -/
theorem deadTrap_of_step_td {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {τ mb : Core m} {i : Fin m} {t : TrapId}
    {hne : (.inl τ : AnyV m k) ≠ .inl (.trap i t .td)}
    {hnm : μ.val (.inl τ) ≠ .inl (.trap i t .td)}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (htok : CoreSingle μ τ)
    (hmb : μ.val (.inl (.trap i t .td)) = .inl mb)
    (hbeat : beatsHL m hm (.trap i t .td) τ mb)
    (htok' : CoreSingle (blockingMove μ hne hnm) mb) :
    DeadTrap (blockingMove μ hne hnm) := by
  have hmb_ne : mb ≠ .trap i t .td := fun h => by
    have h1 := (htok (.trap i t .td)).mp (hmb.trans (congrArg Sum.inl h))
    exact hne (congrArg Sum.inl h1.symm)
  rcases core_partner_mem hacc hmb with h | h | h
  · exact absurd h hmb_ne
  · exact absurd hbeat (not_beatsHL_of_H h)
  · simp [coreHL] at h; subst h; exact ⟨i, t, Or.inl htok'⟩

/-- Shared 8 frozen edges + barrier for `Dead1A`/`Dead1B`/`Dead1C` at `(q, p = q + 1)`. -/
def Dead1Base {m k : ℕ} (q : Fin m) (hq : q.val + 1 < m) (μ : Matching (AnyV m k)) : Prop :=
  let p : Fin m := ⟨q.val + 1, hq⟩
  μ.val (.inl (.bit q .p0)) = .inl (.splt q .p0 false) ∧
  μ.val (.inl (.splt q .p0 true)) = .inl (.bit q .r0) ∧
  μ.val (.inl (.bit q .s0)) = .inl (.bit q .s1) ∧
  μ.val (.inl (.bit q .c1)) = .inl (.bit q .c2) ∧
  μ.val (.inl (.bit p .c1)) = .inl (.bit p .c2) ∧
  μ.val (.inl (.bit p .u)) = .inl (nextL m p) ∧
  μ.val (.inl (.bit p .v)) = .inl (.bit p .w) ∧
  μ.val (.inl (.bit q .u)) = .inl (.bit p .L) ∧
  ∃ τ : Core m, CoreSingle μ τ ∧ ¬ isAbove p τ

private theorem dead1Base_step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)} {σ b mb : Core m}
    {hne : (.inl σ : AnyV m k) ≠ .inl b} {hnm : μ.val (.inl σ) ≠ .inl b}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (htok : CoreSingle μ σ)
    (hL : b ∈ (coreHL m hm σ).2) (hmb : μ.val (.inl b) = .inl mb) (hbeat : beatsHL m hm b σ mb)
    (htok' : CoreSingle (blockingMove μ hne hnm) mb)
    (hb : Dead1Base q hq μ) (hs1p : .bit ⟨q.val + 1, hq⟩ .s1 ≠ σ) :
    Dead1Base q hq (blockingMove μ hne hnm) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  rcases hb with ⟨q1, q2, q3, q4, p1, p2, p3, ql, σ0, hσ0, hna⟩
  have hσeq : σ = σ0 := (hσ0 σ).mp ((htok σ).mpr rfl)
  subst hσeq
  have hp0q : .bit q .p0 ≠ σ := ne_single_of_matched htok q1 (by simp)
  have hsap0q : .splt q .p0 false ≠ σ := ne_single_of_matched htok (by have := μ.2 (.inl (.bit q .p0)); rwa [q1] at this) (by simp)
  have hr0q : .bit q .r0 ≠ σ := ne_single_of_matched htok (by have := μ.2 (.inl (.splt q .p0 true)); rwa [q2] at this) (by simp)
  have hs1q : .bit q .s1 ≠ σ := ne_single_of_matched htok (by have := μ.2 (.inl (.bit q .s0)); rwa [q3] at this) (by simp)
  have hc1q : .bit q .c1 ≠ σ := ne_single_of_matched htok q4 (by simp)
  have hc2q : .bit q .c2 ≠ σ := ne_single_of_matched htok (by have := μ.2 (.inl (.bit q .c1)); rwa [q4] at this) (by simp)
  have hc2p : .bit p .c2 ≠ σ := ne_single_of_matched htok (by have := μ.2 (.inl (.bit p .c1)); rwa [p1] at this) (by simp)
  have hup : .bit p .u ≠ σ := ne_single_of_matched htok p2 (by unfold nextL; split_ifs <;> simp [Fin.ext_iff])
  have hmb_ne_b : mb ≠ b := fun h =>
    (coreHL_nodup_disj_irr m hm σ).2.2.2.2 (((htok b).mp (hmb.trans (congrArg Sum.inl h))) ▸ hL)
  have hmb_adj : mb ∈ (coreHL m hm b).1 ∨ mb ∈ (coreHL m hm b).2 :=
    (core_partner_mem hacc hmb).resolve_left hmb_ne_b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mb, htok', not_isAbove_step hna hup.symm hc2p.symm hL hmb_adj hbeat⟩
  · exact edge_frozen_of_H htok q1 hmb hbeat (by simp [coreHL, splitSrc]) (by intro h; simp [beatsHL, coreHL, hc1q.symm] at h; rcases h with ⟨rfl, h2⟩; simp at h2)
  · exact edge_frozen_of_H htok q2 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hsap0q.symm] at h)
  · exact edge_frozen_of_H htok q3 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hp0q.symm] at h; rcases h with ⟨rfl, h2⟩; simp at h2)
  · exact edge_frozen_of_H htok q4 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hs1q.symm, hr0q.symm] at h)
  · exact edge_frozen_of_H htok p1 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hs1p.symm] at h; rcases h with ⟨rfl, h2⟩; simp at h2)
  · exact edge_frozen_of_H htok p2 hmb hbeat
      (by unfold nextL; split_ifs with hlt
          · simp [coreHL, prevU]
          · simp only [coreHL, List.mem_singleton, Core.bit.injEq, and_true, Fin.ext_iff]
            have : q.val + 1 + 1 ≥ m := not_lt.mp hlt; omega)
      (by intro h; simp [beatsHL, coreHL] at h; exact hc2p h.symm)
  · exact edge_frozen_of_H htok p3 hmb hbeat (by simp [coreHL]) (by
      intro h; have h1 := h.1; simp only [coreHL] at h1
      split_ifs at h1 with hlt
      · simp at h1; rcases h1 with rfl | rfl <;> exact hna (by simp [isAbove, Fin.lt_def])
      · simp at h1)
  · exact edge_frozen_of_H htok ql hmb hbeat (by simp [coreHL, prevU]) (by intro h; simp [beatsHL, coreHL, hc2q.symm] at h)

/-- Static dead invariant `Dead1A`: `Dead1Base` plus `R0`-locked bit `p` (`p1-sa_p1, sb_p1-s1, r1-s0, sa_s0-sb_s0`). -/
def Dead1A {m k : ℕ} (q : Fin m) (hq : q.val + 1 < m) (μ : Matching (AnyV m k)) : Prop :=
  let p : Fin m := ⟨q.val + 1, hq⟩
  Dead1Base q hq μ ∧
  μ.val (.inl (.bit p .p1)) = .inl (.splt p .p1 false) ∧
  μ.val (.inl (.splt p .p1 true)) = .inl (.bit p .s1) ∧
  μ.val (.inl (.bit p .r1)) = .inl (.bit p .s0) ∧
  μ.val (.inl (.splt p .s0 false)) = .inl (.splt p .s0 true)

theorem noKStableReachable_of_dead1A {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hd : Dead1A q hq μ) : NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_inv (Dead1A q hq) ?_ ?_ hacc hp htok hd
  · intro ν ν' σ haccν hpν htokν ⟨hbase, a1, a2, a3, a4⟩ hst
    obtain ⟨b, mb, hne, hnm, hL, hmb, hbeat, rfl, hacc', hp', htok'⟩ :=
      step_token_elim hpν htokν hst
    have hs1 : .bit ⟨q.val + 1, hq⟩ .s1 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .p1 true)); rwa [a2] at this) (by simp)
    have hwp : .bit ⟨q.val + 1, hq⟩ .w ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .v)); rwa [hbase.2.2.2.2.2.2.1] at this) (by simp)
    have hLp : .bit ⟨q.val + 1, hq⟩ .L ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .u)); rwa [hbase.2.2.2.2.2.2.2.1] at this) (by simp)
    have hp1 : .bit ⟨q.val + 1, hq⟩ .p1 ≠ σ := ne_single_of_matched htokν a1 (by simp)
    have hsap1 : .splt ⟨q.val + 1, hq⟩ .p1 false ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .p1)); rwa [a1] at this) (by simp)
    have hs0 : .bit ⟨q.val + 1, hq⟩ .s0 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .r1)); rwa [a3] at this) (by simp)
    have hsbs0 : .splt ⟨q.val + 1, hq⟩ .s0 true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .s0 false)); rwa [a4] at this) (by simp)
    refine ⟨dead1Base_step haccν htokν hL hmb hbeat htok' hbase hs1, ?_, ?_, ?_, ?_⟩
    · exact edge_frozen_of_H htokν a1 hmb hbeat (by simp [coreHL, splitSrc]) (by intro h; simp [beatsHL, coreHL, hsbs0.symm, hLp.symm] at h)
    · exact edge_frozen_of_H htokν a2 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hsap1.symm] at h)
    · exact edge_frozen_of_H htokν a3 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hwp.symm, hp1.symm] at h)
    · exact edge_frozen_of_H htokν a4 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hs0.symm] at h)
  · intro ν σ ⟨hbase, _⟩ htokν
    rcases hbase.2.2.2.2.2.2.2.2 with ⟨σ0, hσ0, hna⟩
    have hσeq : σ = σ0 := (hσ0 σ).mp ((htokν σ).mpr rfl)
    subst hσeq; intro h; subst h; exact hna trivial

/-- Static dead invariant `Dead1B`: `Dead1Base` plus `sa_L-sb_L, p0-s0, sa_s0-sb_s0, p1-sa_p1, sb_p1-s1`. -/
def Dead1B {m k : ℕ} (q : Fin m) (hq : q.val + 1 < m) (μ : Matching (AnyV m k)) : Prop :=
  let p : Fin m := ⟨q.val + 1, hq⟩
  Dead1Base q hq μ ∧
  μ.val (.inl (.splt p .L false)) = .inl (.splt p .L true) ∧
  μ.val (.inl (.bit p .p0)) = .inl (.bit p .s0) ∧
  μ.val (.inl (.splt p .s0 false)) = .inl (.splt p .s0 true) ∧
  μ.val (.inl (.bit p .p1)) = .inl (.splt p .p1 false) ∧
  μ.val (.inl (.splt p .p1 true)) = .inl (.bit p .s1)

theorem noKStableReachable_of_dead1B {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hd : Dead1B q hq μ) : NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_inv (Dead1B q hq) ?_ ?_ hacc hp htok hd
  · intro ν ν' σ haccν hpν htokν ⟨hbase, b1, b2, b3, b4, b5⟩ hst
    obtain ⟨b, mb, hne, hnm, hL, hmb, hbeat, rfl, hacc', hp', htok'⟩ :=
      step_token_elim hpν htokν hst
    have hc1 : .bit ⟨q.val + 1, hq⟩ .c1 ≠ σ := ne_single_of_matched htokν hbase.2.2.2.2.1 (by simp)
    have hLp : .bit ⟨q.val + 1, hq⟩ .L ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .u)); rwa [hbase.2.2.2.2.2.2.2.1] at this) (by simp)
    have hsbL : .splt ⟨q.val + 1, hq⟩ .L true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .L false)); rwa [b1] at this) (by simp)
    have hs0 : .bit ⟨q.val + 1, hq⟩ .s0 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .p0)); rwa [b2] at this) (by simp)
    have hsbs0 : .splt ⟨q.val + 1, hq⟩ .s0 true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .s0 false)); rwa [b3] at this) (by simp)
    have hsap1 : .splt ⟨q.val + 1, hq⟩ .p1 false ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .p1)); rwa [b4] at this) (by simp)
    have hs1 : .bit ⟨q.val + 1, hq⟩ .s1 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .p1 true)); rwa [b5] at this) (by simp)
    refine ⟨dead1Base_step haccν htokν hL hmb hbeat htok' hbase hs1, ?_, ?_, ?_, ?_, ?_⟩
    · exact edge_frozen_of_H htokν b1 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hLp.symm] at h)
    · exact edge_frozen_of_H htokν b2 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hc1.symm, hsbL.symm] at h)
    · exact edge_frozen_of_H htokν b3 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hs0.symm] at h)
    · exact edge_frozen_of_H htokν b4 hmb hbeat (by simp [coreHL, splitSrc]) (by intro h; simp [beatsHL, coreHL, hsbs0.symm, hLp.symm] at h)
    · exact edge_frozen_of_H htokν b5 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hsap1.symm] at h)
  · intro ν σ ⟨hbase, _⟩ htokν
    rcases hbase.2.2.2.2.2.2.2.2 with ⟨σ0, hσ0, hna⟩
    have hσeq : σ = σ0 := (hσ0 σ).mp ((htokν σ).mpr rfl)
    subst hσeq; intro h; subst h; exact hna trivial

/-- Static dead invariant `Dead1C`: `Dead1Base` plus `sa_L-sb_L, p0-s0, sa_s0-sb_s0, p1-r1, sa_p1-sb_p1, s1-r0`. -/
def Dead1C {m k : ℕ} (q : Fin m) (hq : q.val + 1 < m) (μ : Matching (AnyV m k)) : Prop :=
  let p : Fin m := ⟨q.val + 1, hq⟩
  Dead1Base q hq μ ∧
  μ.val (.inl (.splt p .L false)) = .inl (.splt p .L true) ∧
  μ.val (.inl (.bit p .p0)) = .inl (.bit p .s0) ∧
  μ.val (.inl (.splt p .s0 false)) = .inl (.splt p .s0 true) ∧
  μ.val (.inl (.bit p .p1)) = .inl (.bit p .r1) ∧
  μ.val (.inl (.splt p .p1 false)) = .inl (.splt p .p1 true) ∧
  μ.val (.inl (.bit p .s1)) = .inl (.bit p .r0)

theorem noKStableReachable_of_dead1C {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {q : Fin m} {hq : q.val + 1 < m} {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hd : Dead1C q hq μ) : NoKStableReachable hm hk μ := by
  refine noKStableReachable_of_inv (Dead1C q hq) ?_ ?_ hacc hp htok hd
  · intro ν ν' σ haccν hpν htokν ⟨hbase, c1, c2, c3, c4, c5, c6⟩ hst
    obtain ⟨b, mb, hne, hnm, hL, hmb, hbeat, rfl, hacc', hp', htok'⟩ :=
      step_token_elim hpν htokν hst
    have hc1p : .bit ⟨q.val + 1, hq⟩ .c1 ≠ σ := ne_single_of_matched htokν hbase.2.2.2.2.1 (by simp)
    have hLp : .bit ⟨q.val + 1, hq⟩ .L ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit q .u)); rwa [hbase.2.2.2.2.2.2.2.1] at this) (by simp)
    have hsbL : .splt ⟨q.val + 1, hq⟩ .L true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .L false)); rwa [c1] at this) (by simp)
    have hs0 : .bit ⟨q.val + 1, hq⟩ .s0 ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.bit ⟨q.val + 1, hq⟩ .p0)); rwa [c2] at this) (by simp)
    have hsbs0 : .splt ⟨q.val + 1, hq⟩ .s0 true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .s0 false)); rwa [c3] at this) (by simp)
    have hp1 : .bit ⟨q.val + 1, hq⟩ .p1 ≠ σ := ne_single_of_matched htokν c4 (by simp)
    have hsbp1 : .splt ⟨q.val + 1, hq⟩ .p1 true ≠ σ := ne_single_of_matched htokν (by have := ν.2 (.inl (.splt ⟨q.val + 1, hq⟩ .p1 false)); rwa [c5] at this) (by simp)
    have hs1 : .bit ⟨q.val + 1, hq⟩ .s1 ≠ σ := ne_single_of_matched htokν c6 (by simp)
    refine ⟨dead1Base_step haccν htokν hL hmb hbeat htok' hbase hs1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact edge_frozen_of_H htokν c1 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hLp.symm] at h)
    · exact edge_frozen_of_H htokν c2 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hc1p.symm, hsbL.symm] at h)
    · exact edge_frozen_of_H htokν c3 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hs0.symm] at h)
    · exact edge_frozen_of_H htokν c4 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hsbs0.symm, hLp.symm] at h)
    · exact edge_frozen_of_H htokν c5 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, splitSrc, hp1.symm] at h)
    · exact edge_frozen_of_H htokν c6 hmb hbeat (by simp [coreHL]) (by intro h; simp [beatsHL, coreHL, hsbp1.symm] at h; rcases h with ⟨rfl, h2⟩; simp at h2)
  · intro ν σ ⟨hbase, _⟩ htokν
    rcases hbase.2.2.2.2.2.2.2.2 with ⟨σ0, hσ0, hna⟩
    have hσeq : σ = σ0 := (hσ0 σ).mp ((htokν σ).mpr rfl)
    subst hσeq; intro h; subst h; exact hna trivial

end Roommates.Convergence.ShortestPathExpAny
