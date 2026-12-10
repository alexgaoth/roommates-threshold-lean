import Convergence.ReachTargetIndep2kCore

/-!
# Soundness for Bipartite Degree-`2k` Independent-High-Set Target Reachability: `KReachable μ₀ μ* → φ.Satisfiable`

Invariant `SoundInv` tracks:
- `PadsFrozen`: every pad pair `(pA u i, pB u i)` stays matched (both at rank `1`).
- Truth assignment `α`: every variable is either in `VarInit` (crossed) or `VarLocked (!α v)`.
- Every splitter `(c, j)` is either in `SpSafe` (4-state disjunction `S0..S3`) or unlocked by `α`.
- Every clause `c` is either in `ClInit` or has an unlocked true literal under `α`.
-/

namespace Roommates.Convergence.ReachTargetIndep2k

open Roommates.Complexity

def PadsFrozen (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k)) : Prop :=
  ∀ (u : CoreV φ) (i : Fin (2 * k - 3)), μ.val (vPadA u i) = vPadB u i

def VarInit (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k)) (v : Fin φ.numVars) : Prop :=
  ∀ pol : Bool, μ.val (vVar v pol false) = vVar v (!pol) true

def VarLocked (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (v : Fin φ.numVars) (pol : Bool) : Prop :=
  μ.val (vVar v pol false) = vVar v pol true

def SpS0 (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v0) = vSp c j .v1 ∧
  μ.val (vSp c j .v2) = vSp c j .v3 ∧
  μ.val (vSp c j .v4) = vSp c j .v5

def SpS1 (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v0) = vSp c j .v1 ∧
  μ.val (vSp c j .v3) = vSp c j .v4 ∧
  μ.val (vSp c j .v2) = vSp c j .v2 ∧
  μ.val (vSp c j .v5) = vSp c j .v5

def SpS2 (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v1) = vSp c j .v2 ∧
  μ.val (vSp c j .v3) = vSp c j .v4 ∧
  μ.val (vSp c j .v0) = vSp c j .v0 ∧
  μ.val (vSp c j .v5) = vSp c j .v5

def SpS3 (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v0) = vSp c j .v5 ∧
  μ.val (vSp c j .v1) = vSp c j .v2 ∧
  μ.val (vSp c j .v3) = vSp c j .v4

def SpSafe (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  SpS0 φ k μ c j ∨ SpS1 φ k μ c j ∨ SpS2 φ k μ c j ∨ SpS3 φ k μ c j

def ClInit (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k)) (c : Fin φ.clauses.length) : Prop :=
  ∀ j : Fin 3, μ.val (vCl c false j) = vCl c true j

def LitUnlocked (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (α : Fin φ.numVars → Bool) (v : Fin φ.numVars) (pol : Bool) : Prop :=
  α v = pol ∧ ¬ VarInit φ k μ v

def SoundInv (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k)) : Prop :=
  PadsFrozen φ k μ ∧
  ∃ α : Fin φ.numVars → Bool,
    (∀ v, VarInit φ k μ v ∨ VarLocked φ k μ v (!α v)) ∧
    (∀ c j, SpSafe φ k μ c j ∨
      LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2) ∧
    (∀ c, ClInit φ k μ c ∨
      ∃ j : Fin 3, LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2)

theorem soundInv_start (φ : Formula) (k : ℕ) : SoundInv φ k (indepStart φ k) := by
  refine ⟨fun u i => rfl, fun _ => false, ?_, ?_, ?_⟩
  · intro v; left; intro pol; rfl
  · intro c j; left; left; exact ⟨rfl, rfl, rfl⟩
  · intro c; left; intro j; rfl

theorem isKBlockingPair_symm {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b) :
    IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ b a := by
  refine ⟨hb.1.symm, ?_, hb.2.2.2, hb.2.2.1⟩
  intro h; exact hb.2.1 (by rw [← h, μ.2])

theorem not_blocking_of_rank_le_two {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b)
    (hr : (indepProfile φ hk).rank a (μ.val a) ≤ 2) : False := by
  have hpos := (indepProfile φ hk).rank_pos a b hb.1
  have := hb.2.2.1; omega

theorem padsFrozen_not_pad {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b)
    (u : CoreV φ) (i : Fin (2 * k - 3)) (f : Bool) : a ≠ .inr (u, i, f) := by
  rintro rfl
  cases f
  · have hμ : μ.val (vPadA u i) = vPadB u i := hpad u i
    exact not_blocking_of_rank_le_two hb (by rw [hμ, rank_padA_padB φ hk]; omega)
  · have hμ : μ.val (vPadB u i) = vPadA u i := by rw [← hpad u i, μ.2]
    exact not_blocking_of_rank_le_two hb (by rw [hμ, rank_padB_padA φ hk]; omega)

theorem padsFrozen_step {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b) :
    PadsFrozen φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) := by
  intro u i
  have ha : vPadA u i ≠ a := (padsFrozen_not_pad hpad hb u i false).symm
  have hb' : vPadA u i ≠ b := (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) u i false).symm
  have hma : vPadA u i ≠ μ.val a := by
    intro h; have h1 : a = vPadB u i := by rw [← μ.2 a, ← h, hpad u i]
    exact padsFrozen_not_pad hpad hb u i true h1
  have hmb : vPadA u i ≠ μ.val b := by
    intro h; have h1 : b = vPadB u i := by rw [← μ.2 b, ← h, hpad u i]
    exact padsFrozen_not_pad hpad (isKBlockingPair_symm hb) u i true h1
  rw [blockingMove_apply_other μ _ _ ha hb' hma hmb]
  exact hpad u i

theorem varLocked_not_endpoint {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {v : Fin φ.numVars} {pol : Bool}
    (hlk : VarLocked φ k μ v pol) {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b)
    (s : Bool) : a ≠ vVar v pol s := by
  rintro rfl
  cases s
  · have hr := rank_var_own φ hk v pol false
    exact not_blocking_of_rank_le_two hb (by rw [hlk]; exact le_trans hr.le (by omega))
  · have hμ : μ.val (vVar v pol true) = vVar v pol false := by rw [← hlk, μ.2]
    have hr := rank_var_own φ hk v pol true
    exact not_blocking_of_rank_le_two hb (by rw [hμ]; exact le_trans hr.le (by omega))

theorem varLocked_step {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {v : Fin φ.numVars} {pol : Bool}
    (hlk : VarLocked φ k μ v pol) {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b) :
    VarLocked φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) v pol := by
  unfold VarLocked
  have ha : vVar v pol false ≠ a := (varLocked_not_endpoint hlk hb false).symm
  have hb' : vVar v pol false ≠ b :=
    (varLocked_not_endpoint hlk (isKBlockingPair_symm hb) false).symm
  have hma : vVar v pol false ≠ μ.val a := by
    intro h; have h1 : a = vVar v pol true := by rw [← μ.2 a, ← h, hlk]
    exact varLocked_not_endpoint hlk hb true h1
  have hmb : vVar v pol false ≠ μ.val b := by
    intro h; have h1 : b = vVar v pol true := by rw [← μ.2 b, ← h, hlk]
    exact varLocked_not_endpoint hlk (isKBlockingPair_symm hb) true h1
  rw [blockingMove_apply_other μ _ _ ha hb' hma hmb]
  exact hlk

theorem blockingMove_symm {α : Type*} [DecidableEq α] (μ : Matching α) {a b : α}
    (hab : a ≠ b) (hneq : μ.val a ≠ b) (hneq' : μ.val b ≠ a) :
    blockingMove μ hab hneq = blockingMove μ hab.symm hneq' := by
  apply Subtype.ext; ext x
  change blockingMoveFun μ a b x = blockingMoveFun μ b a x
  unfold blockingMoveFun
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hab.symm]
    · simp [hxa, hxb, or_comm]

/-- If a vertex of a `VarInit` variable participates in a `k`-blocking pair, its partner must be
its own-polarity mate `{vVar v₀ pol false, vVar v₀ pol true}`. -/
theorem varInit_blocking_eq {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {v₀ : Fin φ.numVars} (hvi : VarInit φ k μ v₀)
    {pol s : Bool} {b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ (vVar v₀ pol s) b) :
    b = vVar v₀ pol (!s) := by
  have hmem : b ∈ indepList φ k (vVar v₀ pol s) := hb.1
  cases s
  · simp only [vVar, indepList] at hmem
    cases hfo : firstOcc φ v₀ pol with
    | none =>
        simp only [hfo, List.mem_append, List.mem_singleton, mem_padRange] at hmem
        rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
        · rfl
        · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
        · exact absurd (hvi pol) hb.2.1
    | some p =>
        simp only [hfo, List.mem_append, List.mem_singleton, mem_padRange] at hmem
        rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl
        · rfl
        · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
        · exfalso
          have hr1 := rank_varF_sp φ hk hfo
          have hr2 : (indepProfile φ hk).rank (vVar v₀ pol false) (vVar v₀ (!pol) true) = 2 * k := by
            have h := rank_varF_opp φ hk v₀ pol; rw [hfo] at h; exact h
          have hgain := hb.2.2.1
          rw [hvi pol, hr1, hr2] at hgain; omega
        · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
        · exact absurd (hvi pol) hb.2.1
  · simp only [vVar, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
    rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
    · rfl
    · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
    · exfalso
      have hμ : μ.val (vVar v₀ pol true) = vVar v₀ (!pol) false := by
        have h := hvi (!pol); simp at h; rw [← h, μ.2]
      exact hb.2.1 hμ

private theorem soundInv_step_varLock {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {α : Fin φ.numVars → Bool}
    (hvar : ∀ v, VarInit φ k μ v ∨ VarLocked φ k μ v (!α v))
    (hsp : ∀ c j, SpSafe φ k μ c j ∨
      LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2)
    (hcl : ∀ c, ClInit φ k μ c ∨
      ∃ j : Fin 3, LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2)
    {v₀ : Fin φ.numVars} (hvi : VarInit φ k μ v₀) (pol₀ : Bool)
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vVar v₀ pol₀ false) (vVar v₀ pol₀ true)) :
    SoundInv φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) := by
  set μ' := blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1
  have hμT : μ.val (vVar v₀ pol₀ true) = vVar v₀ (!pol₀) false := by
    have h := hvi (!pol₀); simp at h; rw [← h, μ.2]
  have hother : ∀ x : IndepV φ k, (∀ p s, x ≠ vVar v₀ p s) → μ'.val x = μ.val x := by
    intro x hx
    exact blockingMove_apply_other μ _ _ (hx pol₀ false) (hx pol₀ true)
      (by rw [hvi pol₀]; exact hx (!pol₀) true) (by rw [hμT]; exact hx (!pol₀) false)
  have hvi_other : ∀ v : Fin φ.numVars, v ≠ v₀ → (VarInit φ k μ' v ↔ VarInit φ k μ v) := by
    intro v hv
    have heq : ∀ p, μ'.val (vVar v p false) = μ.val (vVar v p false) :=
      fun p => hother _ (fun p' s' h => hv (by injection h with h; injection h with h; exact (Prod.mk.inj h).1))
    simp only [VarInit, heq]
  have hnotvi0 : ¬ VarInit φ k μ' v₀ := by
    intro h
    have h1 : μ'.val (vVar v₀ pol₀ false) = vVar v₀ pol₀ true := blockingMove_apply_left μ _ _
    have h2 := h pol₀; rw [h1] at h2
    have : pol₀ = !pol₀ := by
      injection h2 with h2; injection h2 with h2; exact (Prod.mk.inj (Prod.mk.inj h2).2).1
    cases pol₀ <;> simp at this
  refine ⟨padsFrozen_step hpad hb, Function.update α v₀ (!pol₀), ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = v₀
    · subst hv; right; simp only [Function.update_self, Bool.not_not]
      exact blockingMove_apply_left μ _ _
    · simp only [Function.update_of_ne hv]
      rcases hvar v with hinit | hlk
      · left; exact (hvi_other v hv).2 hinit
      · right; exact varLocked_step hlk hb
  · intro c j
    rcases hsp c j with hsafe | ⟨hα, hnv⟩
    · left
      have hsp_eq : ∀ r : SpRole, μ'.val (vSp c j r) = μ.val (vSp c j r) :=
        fun r => hother _ (fun _ _ h => by cases h)
      rcases hsafe with ⟨h0, h2, h4⟩ | ⟨h0, h3, h2, h5⟩ | ⟨h1, h3, h0, h5⟩ | ⟨h0, h1, h3⟩
      · left; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h2, by rw [hsp_eq]; exact h4⟩
      · right; left; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h3,
          by rw [hsp_eq]; exact h2, by rw [hsp_eq]; exact h5⟩
      · right; right; left; exact ⟨by rw [hsp_eq]; exact h1, by rw [hsp_eq]; exact h3,
          by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h5⟩
      · right; right; right; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h1,
          by rw [hsp_eq]; exact h3⟩
    · right
      have hv : (φ.clauses[c] j).1 ≠ v₀ := fun heq => hnv (heq ▸ hvi)
      exact ⟨by rw [Function.update_of_ne hv]; exact hα,
        fun h => hnv ((hvi_other _ hv).1 h)⟩
  · intro c
    rcases hcl c with hci | ⟨j, hα, hnv⟩
    · left; intro j
      rw [hother _ (fun _ _ h => by cases h)]; exact hci j
    · right; refine ⟨j, ?_⟩
      have hv : (φ.clauses[c] j).1 ≠ v₀ := fun heq => hnv (heq ▸ hvi)
      exact ⟨by rw [Function.update_of_ne hv]; exact hα,
        fun h => hnv ((hvi_other _ hv).1 h)⟩


theorem spSafe_not_v1_next {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {c c' : Fin φ.clauses.length} {j j' : Fin 3}
    (hsafe : SpSafe φ k μ c j) (hnx : nextInChain φ (c, j) = some (c', j')) :
    ¬ IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v1) (vSp c' j' .v0) := by
  intro hb
  have hr1 := rank_sp_v1_next φ hk hnx
  have hgain := hb.2.2.1
  rcases hsafe with ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, h1, _⟩
  · have hμ : μ.val (vSp c j .v1) = vSp c j .v0 := by rw [← h0, μ.2]
    have hr2 : (indepProfile φ hk).rank (vSp c j .v1) (vSp c j .v0) = 2 * k := by
      have h := rank_sp_v1_v0 φ hk c j; rw [hnx] at h; exact h
    rw [hμ, hr1, hr2] at hgain; omega
  · have hμ : μ.val (vSp c j .v1) = vSp c j .v0 := by rw [← h0, μ.2]
    have hr2 : (indepProfile φ hk).rank (vSp c j .v1) (vSp c j .v0) = 2 * k := by
      have h := rank_sp_v1_v0 φ hk c j; rw [hnx] at h; exact h
    rw [hμ, hr1, hr2] at hgain; omega
  · exact not_blocking_of_rank_le_two hb (by rw [h1, rank_sp_v1_v2 φ hk]; omega)
  · exact not_blocking_of_rank_le_two hb (by rw [h1, rank_sp_v1_v2 φ hk]; omega)

theorem spSafe_not_v4_clX {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {c : Fin φ.clauses.length} {j : Fin 3}
    (hsafe : SpSafe φ k μ c j) :
    ¬ IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v4) (vCl c false j) := by
  intro hb
  have hr1 := rank_sp_v4_clX φ hk c j
  have hgain := hb.2.2.1
  rcases hsafe with ⟨_, _, h4⟩ | ⟨_, h3, _, _⟩ | ⟨_, h3, _, _⟩ | ⟨_, _, h3⟩
  · have hr2 := rank_sp_v4_v5 φ hk c j
    rw [h4, hr1, hr2] at hgain; omega
  · have hμ : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    exact not_blocking_of_rank_le_two hb (by rw [hμ, rank_sp_v4_v3 φ hk]; omega)
  · have hμ : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    exact not_blocking_of_rank_le_two hb (by rw [hμ, rank_sp_v4_v3 φ hk]; omega)
  · have hμ : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    exact not_blocking_of_rank_le_two hb (by rw [hμ, rank_sp_v4_v3 φ hk]; omega)

theorem spSafe_partner_in {φ : Formula} {k : ℕ}
    {μ : Matching (IndepV φ k)} {c : Fin φ.clauses.length} {j : Fin 3}
    (hsafe : SpSafe φ k μ c j) (r : SpRole) :
    ∃ r' : SpRole, μ.val (vSp c j r) = vSp c j r' := by
  rcases hsafe with ⟨h0, h2, h4⟩ | ⟨h0, h3, h2, h5⟩ | ⟨h1, h3, h0, h5⟩ | ⟨h0, h1, h3⟩
  · cases r
    · exact ⟨.v1, h0⟩
    · exact ⟨.v0, by rw [← h0, μ.2]⟩
    · exact ⟨.v3, h2⟩
    · exact ⟨.v2, by rw [← h2, μ.2]⟩
    · exact ⟨.v5, h4⟩
    · exact ⟨.v4, by rw [← h4, μ.2]⟩
  · cases r
    · exact ⟨.v1, h0⟩
    · exact ⟨.v0, by rw [← h0, μ.2]⟩
    · exact ⟨.v2, h2⟩
    · exact ⟨.v4, h3⟩
    · exact ⟨.v3, by rw [← h3, μ.2]⟩
    · exact ⟨.v5, h5⟩
  · cases r
    · exact ⟨.v0, h0⟩
    · exact ⟨.v2, h1⟩
    · exact ⟨.v1, by rw [← h1, μ.2]⟩
    · exact ⟨.v4, h3⟩
    · exact ⟨.v3, by rw [← h3, μ.2]⟩
    · exact ⟨.v5, h5⟩
  · cases r
    · exact ⟨.v5, h0⟩
    · exact ⟨.v2, h1⟩
    · exact ⟨.v1, by rw [← h1, μ.2]⟩
    · exact ⟨.v4, h3⟩
    · exact ⟨.v3, by rw [← h3, μ.2]⟩
    · exact ⟨.v0, by rw [← h0, μ.2]⟩

private theorem spS0_to_S1 {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {c : Fin φ.clauses.length} {j : Fin 3}
    (hs0 : SpS0 φ k μ c j)
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v3) (vSp c j .v4)) :
    SpS1 φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) c j := by
  rcases hs0 with ⟨h0, h2, h4⟩
  have h3 : μ.val (vSp c j .v3) = vSp c j .v2 := by rw [← h2, μ.2]
  refine ⟨?_, blockingMove_apply_left μ _ _, ?_, ?_⟩
  · rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h3]; simp [vSp]) (by rw [h4]; simp [vSp])]; exact h0
  · change blockingMoveFun μ (vSp c j .v3) (vSp c j .v4) (vSp c j .v2) = vSp c j .v2
    simp [blockingMoveFun, h3, vSp]
  · change blockingMoveFun μ (vSp c j .v3) (vSp c j .v4) (vSp c j .v5) = vSp c j .v5
    simp [blockingMoveFun, h4, vSp]

private theorem spS1_to_S2 {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {c : Fin φ.clauses.length} {j : Fin 3}
    (hs1 : SpS1 φ k μ c j)
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v1) (vSp c j .v2)) :
    SpS2 φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) c j := by
  rcases hs1 with ⟨h0, h3, h2, h5⟩
  have h1 : μ.val (vSp c j .v1) = vSp c j .v0 := by rw [← h0, μ.2]
  refine ⟨blockingMove_apply_left μ _ _, ?_, ?_, ?_⟩
  · rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1]; simp [vSp]) (by rw [h2]; simp [vSp])]; exact h3
  · change blockingMoveFun μ (vSp c j .v1) (vSp c j .v2) (vSp c j .v0) = vSp c j .v0
    simp [blockingMoveFun, h1, vSp]
  · rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1]; simp [vSp]) (by rw [h2]; simp [vSp])]; exact h5

private theorem spS2_to_S3 {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {c : Fin φ.clauses.length} {j : Fin 3}
    (hs2 : SpS2 φ k μ c j)
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v0) (vSp c j .v5)) :
    SpS3 φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) c j := by
  rcases hs2 with ⟨h1, h3, h0, h5⟩
  refine ⟨blockingMove_apply_left μ _ _, ?_, ?_⟩
  · rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h0]; simp [vSp]) (by rw [h5]; simp [vSp])]; exact h1
  · rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h0]; simp [vSp]) (by rw [h5]; simp [vSp])]; exact h3


private theorem spSafe_step_endpoint {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {c : Fin φ.clauses.length} {j : Fin 3} (hsafe : SpSafe φ k μ c j)
    (hno_inp : ¬ IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v0) (spInput φ k c j))
    {r : SpRole} {b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ (vSp c j r) b) :
    SpSafe φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) c j := by
  have hmem : b ∈ indepList φ k (vSp c j r) := hb.1
  rcases hsafe with hs0 | hs1 | hs2 | hs3
  · -- S0: v0↔v1, v2↔v3, v4↔v5
    rcases hs0 with ⟨h0, h2, h4⟩
    have h1 : μ.val (vSp c j .v1) = vSp c j .v0 := by rw [← h0, μ.2]
    have h3 : μ.val (vSp c j .v3) = vSp c j .v2 := by rw [← h2, μ.2]
    have h5 : μ.val (vSp c j .v5) = vSp c j .v4 := by rw [← h4, μ.2]
    cases r
    · simp only [vSp, indepList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_padRange] at hmem
      rcases hmem with ((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl
      · exact absurd hb hno_inp
      · have hg := hb.2.2.1
        rw [h0, rank_sp_v0_v5 φ hk, rank_sp_v0_v1 φ hk] at hg; omega
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h0 hb.2.1
    · simp only [vSp, indepList] at hmem
      cases hnx : nextInChain φ (c, j) with
      | none =>
          simp only [hnx, List.mem_append, List.mem_singleton, mem_padRange] at hmem
          rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
          · have hg := hb.2.2.2
            rw [h2, rank_sp_v2_v1 φ hk, rank_sp_v2_v3 φ hk] at hg; omega
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd h1 hb.2.1
      | some p =>
          simp only [hnx, List.mem_append, List.mem_singleton, mem_padRange] at hmem
          rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl
          · have hg := hb.2.2.2
            rw [h2, rank_sp_v2_v1 φ hk, rank_sp_v2_v3 φ hk] at hg; omega
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd hb (spSafe_not_v1_next (Or.inl ⟨h0, h2, h4⟩) hnx)
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd h1 hb.2.1
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (((⟨_, _, _, rfl⟩ | rfl) | ⟨_, _, _, rfl⟩) | rfl)
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · have hg := hb.2.2.1
        rw [h2, rank_sp_v2_v1 φ hk, rank_sp_v2_v3 φ hk] at hg; omega
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h2 hb.2.1
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
      · exact Or.inr (Or.inl (spS0_to_S1 ⟨h0, h2, h4⟩ hb))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h3 hb.2.1
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl
      · have hb' := isKBlockingPair_symm hb
        rw [blockingMove_symm μ _ _ hb'.2.1]
        exact Or.inr (Or.inl (spS0_to_S1 ⟨h0, h2, h4⟩ hb'))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd hb (spSafe_not_v4_clX (Or.inl ⟨h0, h2, h4⟩))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h4 hb.2.1
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
      · have hg := hb.2.2.2
        rw [h0, rank_sp_v0_v5 φ hk, rank_sp_v0_v1 φ hk] at hg; omega
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h5 hb.2.1
  · -- S1: v0↔v1, v3↔v4, v2 single, v5 single
    rcases hs1 with ⟨h0, h3, h2, h5⟩
    have h1 : μ.val (vSp c j .v1) = vSp c j .v0 := by rw [← h0, μ.2]
    have h4 : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    cases r
    · simp only [vSp, indepList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_padRange] at hmem
      rcases hmem with ((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl
      · exact absurd hb hno_inp
      · have hg := hb.2.2.1
        rw [h0, rank_sp_v0_v5 φ hk, rank_sp_v0_v1 φ hk] at hg; omega
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact absurd h0 hb.2.1
    · simp only [vSp, indepList] at hmem
      cases hnx : nextInChain φ (c, j) with
      | none =>
          simp only [hnx, List.mem_append, List.mem_singleton, mem_padRange] at hmem
          rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
          · exact Or.inr (Or.inr (Or.inl (spS1_to_S2 ⟨h0, h3, h2, h5⟩ hb)))
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd h1 hb.2.1
      | some p =>
          simp only [hnx, List.mem_append, List.mem_singleton, mem_padRange] at hmem
          rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl
          · exact Or.inr (Or.inr (Or.inl (spS1_to_S2 ⟨h0, h3, h2, h5⟩ hb)))
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd hb (spSafe_not_v1_next (Or.inr (Or.inl ⟨h0, h3, h2, h5⟩)) hnx)
          · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
          · exact absurd h1 hb.2.1
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (((⟨_, _, _, rfl⟩ | rfl) | ⟨_, _, _, rfl⟩) | rfl)
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · have hb' := isKBlockingPair_symm hb
        rw [blockingMove_symm μ _ _ hb'.2.1]
        exact Or.inr (Or.inr (Or.inl (spS1_to_S2 ⟨h0, h3, h2, h5⟩ hb')))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact (not_blocking_of_rank_le_two (isKBlockingPair_symm hb)
          (by rw [h3, rank_sp_v3_v4 φ hk]; omega)).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h3, rank_sp_v3_v4 φ hk]; omega)).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h4, rank_sp_v4_v3 φ hk]; omega)).elim
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
      · have hg := hb.2.2.2
        rw [h0, rank_sp_v0_v5 φ hk, rank_sp_v0_v1 φ hk] at hg; omega
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact (not_blocking_of_rank_le_two (isKBlockingPair_symm hb)
          (by rw [h4, rank_sp_v4_v3 φ hk]; omega)).elim
  · -- S2: v1↔v2, v3↔v4, v0 single, v5 single
    rcases hs2 with ⟨h1, h3, h0, h5⟩
    have h2 : μ.val (vSp c j .v2) = vSp c j .v1 := by rw [← h1, μ.2]
    have h4 : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    cases r
    · simp only [vSp, indepList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_padRange] at hmem
      rcases hmem with ((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl
      · exact absurd hb hno_inp
      · exact Or.inr (Or.inr (Or.inr (spS2_to_S3 ⟨h1, h3, h0, h5⟩ hb)))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact (not_blocking_of_rank_le_two (isKBlockingPair_symm hb)
          (by rw [h1, rank_sp_v1_v2 φ hk]; omega)).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h1, rank_sp_v1_v2 φ hk]; omega)).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h2, rank_sp_v2_v1 φ hk])).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h3, rank_sp_v3_v4 φ hk]; omega)).elim
    · exact (not_blocking_of_rank_le_two hb (by rw [h4, rank_sp_v4_v3 φ hk]; omega)).elim
    · simp only [vSp, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
      · have hb' := isKBlockingPair_symm hb
        rw [blockingMove_symm μ _ _ hb'.2.1]
        exact Or.inr (Or.inr (Or.inr (spS2_to_S3 ⟨h1, h3, h0, h5⟩ hb')))
      · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
      · exact (not_blocking_of_rank_le_two (isKBlockingPair_symm hb)
          (by rw [h4, rank_sp_v4_v3 φ hk]; omega)).elim
  · -- S3: all 6 vertices have rank ≤ 2
    rcases hs3 with ⟨h0, h1, h3⟩
    have h2 : μ.val (vSp c j .v2) = vSp c j .v1 := by rw [← h1, μ.2]
    have h4 : μ.val (vSp c j .v4) = vSp c j .v3 := by rw [← h3, μ.2]
    have h5 : μ.val (vSp c j .v5) = vSp c j .v0 := by rw [← h0, μ.2]
    exfalso; cases r
    · exact not_blocking_of_rank_le_two hb (by rw [h0, rank_sp_v0_v5 φ hk])
    · exact not_blocking_of_rank_le_two hb (by rw [h1, rank_sp_v1_v2 φ hk]; omega)
    · exact not_blocking_of_rank_le_two hb (by rw [h2, rank_sp_v2_v1 φ hk])
    · exact not_blocking_of_rank_le_two hb (by rw [h3, rank_sp_v3_v4 φ hk]; omega)
    · exact not_blocking_of_rank_le_two hb (by rw [h4, rank_sp_v4_v3 φ hk]; omega)
    · exact not_blocking_of_rank_le_two hb (by rw [h5, rank_sp_v5_v0 φ hk]; omega)


private theorem spSafe_not_v0_inp {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} {α : Fin φ.numVars → Bool}
    (hvar : ∀ v, VarInit φ k μ v ∨ VarLocked φ k μ v (!α v))
    (hsp : ∀ c j, SpSafe φ k μ c j ∨
      LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2)
    {c : Fin φ.clauses.length} {j : Fin 3}
    (hnoA : ∀ v p s, VarInit φ k μ v → spInput φ k c j ≠ vVar v p s)
    (hnl : ¬ LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2) :
    ¬ IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v0) (spInput φ k c j) := by
  intro hb
  have h1 : spInput φ k c j = match prevInChain φ (c, j) with
      | some (c', j') => vSp c' j' .v1
      | none => vVar (φ.clauses[c] j).1 (φ.clauses[c] j).2 false := rfl
  cases hp : prevInChain φ (c, j) with
  | none =>
      have hinp : spInput φ k c j = vVar (φ.clauses[c] j).1 (φ.clauses[c] j).2 false := by
        rw [h1, hp]
      rw [hinp] at hb
      have hnv : ¬ VarInit φ k μ (φ.clauses[c] j).1 := by
        intro hvi; exact hnoA _ _ _ hvi hinp
      have hlk : VarLocked φ k μ (φ.clauses[c] j).1 (!α (φ.clauses[c] j).1) :=
        (hvar _).resolve_left hnv
      have hpol : (φ.clauses[c] j).2 = !α (φ.clauses[c] j).1 := by
        have hne : α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := fun h => hnl ⟨h, hnv⟩
        revert hne; cases α (φ.clauses[c] j).1 <;> cases (φ.clauses[c] j).2 <;> decide
      rw [hpol] at hb
      exact varLocked_not_endpoint hlk (isKBlockingPair_symm hb) false rfl
  | some p =>
      have hinp : spInput φ k c j = vSp p.1 p.2 .v1 := by rw [h1, hp]
      rw [hinp] at hb
      have hlit : φ.clauses[p.1] p.2 = φ.clauses[c] j := prevInChain_lit φ hp
      have hsafe' : SpSafe φ k μ p.1 p.2 :=
        (hsp p.1 p.2).resolve_right (by rw [hlit]; exact hnl)
      have hnx : nextInChain φ (p.1, p.2) = some (c, j) :=
        (nextInChain_iff_prevInChain φ p (c, j)).2 hp
      exact spSafe_not_v1_next hsafe' hnx (isKBlockingPair_symm hb)

private theorem spSafe_step {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {α : Fin φ.numVars → Bool}
    (hvar : ∀ v, VarInit φ k μ v ∨ VarLocked φ k μ v (!α v))
    (hsp : ∀ c j, SpSafe φ k μ c j ∨
      LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2)
    {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b)
    {c : Fin φ.clauses.length} {j : Fin 3}
    (hsafe : SpSafe φ k μ c j)
    (hnl : ¬ LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2) :
    SpSafe φ k (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) c j := by
  by_cases hit : ∃ r : SpRole, a = vSp c j r ∨ b = vSp c j r
  · have hno_inp : ¬ IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
        (vSp c j .v0) (spInput φ k c j) := by
      intro hb0
      exact spSafe_not_v0_inp hvar hsp
        (fun v p s hvi heq => by
          have hb0' := isKBlockingPair_symm hb0
          rw [heq] at hb0'
          have hbq := varInit_blocking_eq hpad hvi hb0'
          simp [vVar, vSp] at hbq)
        hnl hb0
    rcases hit with ⟨r, rfl | rfl⟩
    · exact spSafe_step_endpoint hpad hsafe hno_inp hb
    · have hb' := isKBlockingPair_symm hb
      rw [blockingMove_symm μ _ _ hb'.2.1]
      exact spSafe_step_endpoint hpad hsafe hno_inp hb'
  · push_neg at hit
    set μ' := blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1
    have hsp_eq : ∀ r : SpRole, μ'.val (vSp c j r) = μ.val (vSp c j r) := by
      intro r
      obtain ⟨r', hr'⟩ := spSafe_partner_in hsafe r
      exact blockingMove_apply_other μ _ _ (hit r).1.symm (hit r).2.symm
        (fun h => (hit r').1 (by rw [← μ.2 a, ← h, hr']))
        (fun h => (hit r').2 (by rw [← μ.2 b, ← h, hr']))
    rcases hsafe with ⟨h0, h2, h4⟩ | ⟨h0, h3, h2, h5⟩ | ⟨h1, h3, h0, h5⟩ | ⟨h0, h1, h3⟩
    · left; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h2, by rw [hsp_eq]; exact h4⟩
    · right; left; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h3,
        by rw [hsp_eq]; exact h2, by rw [hsp_eq]; exact h5⟩
    · right; right; left; exact ⟨by rw [hsp_eq]; exact h1, by rw [hsp_eq]; exact h3,
        by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h5⟩
    · right; right; right; exact ⟨by rw [hsp_eq]; exact h0, by rw [hsp_eq]; exact h1,
        by rw [hsp_eq]; exact h3⟩

private theorem clInit_blocking_eq {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hpad : PadsFrozen φ k μ)
    {c : Fin φ.clauses.length} (hci : ClInit φ k μ c)
    {isY : Bool} {j : Fin 3} {b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ (vCl c isY j) b) :
    isY = false ∧ b = vSp c j .v4 := by
  have hmem : b ∈ indepList φ k (vCl c isY j) := hb.1
  cases isY
  · simp only [vCl, indepList, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_padRange] at hmem
    rcases hmem with ((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso; have hg := hb.2.2.1
      rw [hci j, rank_clX_next φ hk, rank_clX_own φ hk] at hg; omega
    · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
    · exact absurd (hci j) hb.2.1
  · exfalso
    simp only [vCl, indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
    rcases hmem with (rfl | ⟨_, _, _, rfl⟩) | rfl
    · have hg := hb.2.2.2
      rw [hci (prev3 j)] at hg
      have h1 : (vCl c true j : IndepV φ k) = vCl c true (next3 (prev3 j)) := by rw [next3_prev3]
      rw [h1, rank_clX_next φ hk, rank_clX_own φ hk] at hg; omega
    · exact absurd rfl (padsFrozen_not_pad hpad (isKBlockingPair_symm hb) _ _ false)
    · have hμ : μ.val (vCl c true j) = vCl c false j := by rw [← hci j, μ.2]
      exact hb.2.1 hμ

theorem soundInv_step {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (IndepV φ k)}
    (hinv : SoundInv φ k μ)
    (hstep : KBlockingStep (indepGraph φ hk) (indepProfile φ hk).rank k μ μ') :
    SoundInv φ k μ' := by
  rcases hstep with ⟨_, a, b, hb, rfl⟩
  rcases hinv with ⟨hpad, α, hvar, hsp, hcl⟩
  by_cases hA : ∃ v₀ pol s, VarInit φ k μ v₀ ∧ (a = vVar v₀ pol s ∨ b = vVar v₀ pol s)
  · rcases hA with ⟨v₀, pol, s, hvi, rfl | rfl⟩
    · have hbeq := varInit_blocking_eq hpad hvi hb
      subst hbeq
      cases s
      · exact soundInv_step_varLock hpad hvar hsp hcl hvi pol hb
      · have hb' := isKBlockingPair_symm hb
        rw [blockingMove_symm μ _ _ hb'.2.1]
        exact soundInv_step_varLock hpad hvar hsp hcl hvi pol hb'
    · have hb' := isKBlockingPair_symm hb
      rw [blockingMove_symm μ _ _ hb'.2.1]
      have haeq := varInit_blocking_eq hpad hvi hb'
      subst haeq
      cases s
      · exact soundInv_step_varLock hpad hvar hsp hcl hvi pol hb'
      · have hb'' := isKBlockingPair_symm hb'
        rw [blockingMove_symm μ _ _ hb''.2.1]
        exact soundInv_step_varLock hpad hvar hsp hcl hvi pol hb''
  · push_neg at hA
    have hnoA : ∀ v p s, VarInit φ k μ v → a ≠ vVar v p s ∧ b ≠ vVar v p s :=
      fun v p s hvi => hA v p s hvi
    set μ' := blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1
    have hvi_iff : ∀ v, VarInit φ k μ' v ↔ VarInit φ k μ v := by
      intro v; constructor
      · intro hvi'
        rcases hvar v with hvi | hlk
        · exact hvi
        · exfalso
          have hlk' := varLocked_step hlk hb
          have h1 := hvi' (!α v); rw [hlk'] at h1
          have h2 : (!α v) = !(!α v) := by
            injection h1 with h1; injection h1 with h1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1
          cases α v <;> simp at h2
      · intro hvi pol
        have hma : vVar v pol false ≠ μ.val a := fun h =>
          (hnoA v (!pol) true hvi).1 (by rw [← μ.2 a, ← h, hvi pol])
        have hmb : vVar v pol false ≠ μ.val b := fun h =>
          (hnoA v (!pol) true hvi).2 (by rw [← μ.2 b, ← h, hvi pol])
        rw [blockingMove_apply_other μ _ _ (hnoA v pol false hvi).1.symm
          (hnoA v pol false hvi).2.symm hma hmb]
        exact hvi pol
    have hlu_mono : ∀ v pol, LitUnlocked φ k μ α v pol → LitUnlocked φ k μ' α v pol :=
      fun v pol ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hvi_iff v).1 h)⟩
    refine ⟨padsFrozen_step hpad hb, α, ?_, ?_, ?_⟩
    · intro v
      rcases hvar v with hvi | hlk
      · left; exact (hvi_iff v).2 hvi
      · right; exact varLocked_step hlk hb
    · intro c j
      by_cases hlu : LitUnlocked φ k μ α (φ.clauses[c] j).1 (φ.clauses[c] j).2
      · right; exact hlu_mono _ _ hlu
      · left
        have hsafe := (hsp c j).resolve_right hlu
        exact spSafe_step hpad hvar hsp hb hsafe hlu
    · intro c
      rcases hcl c with hci | ⟨j, hlu⟩
      · by_cases hclhit : ∃ isY j, a = vCl c isY j ∨ b = vCl c isY j
        · rcases hclhit with ⟨isY, j, rfl | rfl⟩
          · obtain ⟨rfl, rfl⟩ := clInit_blocking_eq hpad hci hb
            have hns : ¬ SpSafe φ k μ c j :=
              fun hs => spSafe_not_v4_clX hs (isKBlockingPair_symm hb)
            right; exact ⟨j, hlu_mono _ _ ((hsp c j).resolve_left hns)⟩
          · obtain ⟨rfl, rfl⟩ := clInit_blocking_eq hpad hci (isKBlockingPair_symm hb)
            have hns : ¬ SpSafe φ k μ c j :=
              fun hs => spSafe_not_v4_clX hs hb
            right; exact ⟨j, hlu_mono _ _ ((hsp c j).resolve_left hns)⟩
        · push_neg at hclhit
          left; intro j
          have hma : vCl c false j ≠ μ.val a := fun h =>
            (hclhit true j).1 (by rw [← μ.2 a, ← h, hci j])
          have hmb : vCl c false j ≠ μ.val b := fun h =>
            (hclhit true j).2 (by rw [← μ.2 b, ← h, hci j])
          rw [blockingMove_apply_other μ _ _ (hclhit false j).1.symm
            (hclhit false j).2.symm hma hmb]
          exact hci j
      · right; exact ⟨j, hlu_mono _ _ hlu⟩

theorem soundInv_kReachable {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)}
    (hreach : KReachable (indepGraph φ hk) (indepProfile φ hk).rank k (indepStart φ k) μ) :
    SoundInv φ k μ := by
  induction hreach with
  | refl => exact soundInv_start φ k
  | tail _ hstep ih => exact soundInv_step ih hstep

/-- Soundness: if `μ*` is `k`-reachable from `μ₀` in `indepProfile φ hk`, then `φ` is
satisfiable. -/
theorem indep2k_sound (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hreach : KReachable (indepGraph φ hk) (indepProfile φ hk).rank k
      (indepStart φ k) (indepTarget φ k)) :
    φ.Satisfiable := by
  rcases soundInv_kReachable hreach with ⟨_, α, _, _, hcl⟩
  refine ⟨α, fun c => ?_⟩
  rcases hcl c with hci | ⟨j, hα, _⟩
  · exfalso
    have h0 := hci 0
    simp only [indepTarget_apply, indepTargetFun, vCl] at h0
    have h1 : next3 (0 : Fin 3) = 0 := by
      injection h0 with h0; injection h0 with h0; injection h0 with h0
      exact (Prod.mk.inj (Prod.mk.inj h0).2).2
    exact next3_ne 0 h1
  · exact ⟨j, hα⟩

end Roommates.Convergence.ReachTargetIndep2k
