import Convergence.WeakProfileDeg2k

/-!
# Complexity of Single-Instance Weak `k`-Convergence from Every Acceptable Start

This module proves two results for single-instance weak `k`-convergence (`WeakConverges`):
1. **Obstruction on `activeDeg2k` (`not_weakConverges_activeDeg2k`)**: for every `k ≥ 2` and
   every 3-SAT formula `φ` with `0 < φ.clauses.length`, the empty-start reduction
   `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` of `Convergence.WeakProfileDeg2k` fails
   `WeakConverges` (from `activeDeg2kTrapStart φ k`, no `k`-stable matching is reachable).
2. **Reduction for `WeakConverges` (incomplete lists and complete graphs `K_N`, `k ≥ 2`)**:
   extending `Complexity.NPComplete` with a 4-vertex chorded `C₄` reset gadget
   (`CleanV φ k = Fin 4 ⊕ V φ k`, `|CleanV φ k| = 4n + 12m + 4k + 2`) yields
   `WeakConverges G p.rank k ↔ φ.Satisfiable` for both `cleanGraphInc` and `⊤`
   (`cleanProfileComp` and `RoommatesEven.Upstream.CompleteProfile` `cleanCompleteProfile`),
   together with equivalence to `WeakConvergesFromEmpty` and `∃ μ, IsKStable`.

Combined with two external complexity facts not formalized in Lean — (1) 3-SAT is NP-hard and
(2) for each fixed (or unary) `k ≥ 2`, the linear-size instance is computable in polynomial time —
this establishes NP-hardness of deciding `WeakConverges` for each fixed `k ≥ 2` on incomplete
lists and complete graphs `K_N`. Caveats: `cleanGraphInc` has unbounded degree (`Δ = N - 1`),
no complexity upper bound (NP vs. `Π₂ᵖ` vs. PSPACE) is proved, and the reduction does not address
instances promised to admit a `k`-stable matching.
-/

namespace Roommates.Convergence.WeakProfileEachStart

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDeg2k

section ActiveDeg2kTrap

open Roommates.Complexity.DegreeRestrictions

/-- Any mutual rank-`(1, 1)` matched edge cannot be broken by any `k`-blocking step (`k ≥ 1`). -/
theorem kReachable_preserves_rank_one_edge {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ x y, G.Adj x y → 1 ≤ rank x y)
    {u v : α} (hru : rank u v = 1) (hrv : rank v u = 1)
    {μ₀ μ : Matching α} (hreach : KReachable G rank k μ₀ μ) (h0 : μ₀.val u = v) :
    μ.val u = v := by
  induction hreach with
  | refl => exact h0
  | @tail μ₁ _ _ hstep ih =>
    rcases hstep with ⟨_, a, b, ⟨hadj, hne, ha, hb⟩, rfl⟩
    have hv : μ₁.val v = u := by rw [← ih]; exact μ₁.2 u
    have hna : a ≠ u := by intro h; subst h; have := hpos a b hadj; rw [ih, hru] at ha; omega
    have hnb : b ≠ u := by intro h; subst h; have := hpos b a hadj.symm; rw [ih, hru] at hb; omega
    have hna' : a ≠ v := by intro h; subst h; have := hpos a b hadj; rw [hv, hrv] at ha; omega
    have hnb' : b ≠ v := by intro h; subst h; have := hpos b a hadj.symm; rw [hv, hrv] at hb; omega
    have hpa : u ≠ μ₁.val a := fun h => hna' (by rw [← ih, h, μ₁.2])
    have hpb : u ≠ μ₁.val b := fun h => hnb' (by rw [← ih, h, μ₁.2])
    rw [blockingMove_apply_other μ₁ (G.ne_of_adj hadj) hne hna.symm hnb.symm hpa hpb, ih]

/-- For `k ≥ 2`, if `μ₀` leaves every leaf of `activeDeg2kGraph φ k` single, so does every
matching reachable from `μ₀`. -/
theorem kReachable_activeDeg2k_no_leaf {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ₀ μ : Matching (VActiveDeg2k φ k)}
    (hreach : KReachable (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k μ₀ μ)
    (h0 : ∀ l, μ₀.val (.inr l) = .inr l) :
    ∀ l, μ.val (.inr l) = .inr l := by
  induction hreach with
  | refl => exact h0
  | @tail μ₁ _ _ hstep ih =>
    intro l
    rcases hstep with ⟨_, a, b, ⟨hadj, hne, ha, hb⟩, rfl⟩
    have hleaf_ne : ∀ (l' : Σ h : ActiveRealV φ, {r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true})
        (y : VActiveDeg2k φ k), (activeDeg2kGraph φ k).Adj (.inr l') y →
        ¬ ((activeDeg2kProfile φ hk).rank (.inr l') y + k ≤
            (activeDeg2kProfile φ hk).rank (.inr l') (μ₁.val (.inr l'))) := by
      intro l' y hy hle
      cases y with
      | inr _ => exact hy
      | inl x =>
        have hxeq : x = l'.1 := hy
        have h1 : (activeDeg2kProfile φ hk).rank (.inr l') (.inl x) = 1 := by
          change activeDeg2kRank φ k (.inr l') (.inl x) = 1
          simp [activeDeg2kRank, hxeq]
        have h2 : (activeDeg2kProfile φ hk).rank (.inr l') (.inr l') = 2 := rfl
        rw [ih l', h1, h2] at hle; omega
    have ha_inl : ∀ l', a ≠ .inr l' := fun l' h => by subst h; exact hleaf_ne l' b hadj ha
    have hb_inl : ∀ l', b ≠ .inr l' := fun l' h => by subst h; exact hleaf_ne l' a hadj.symm hb
    have hna : (.inr l : VActiveDeg2k φ k) ≠ a := fun h => ha_inl l h.symm
    have hnb : (.inr l : VActiveDeg2k φ k) ≠ b := fun h => hb_inl l h.symm
    have hpa : (.inr l : VActiveDeg2k φ k) ≠ μ₁.val a := fun h => by
      have := congrArg μ₁.val h; rw [ih l, μ₁.2] at this; exact ha_inl l this.symm
    have hpb : (.inr l : VActiveDeg2k φ k) ≠ μ₁.val b := fun h => by
      have := congrArg μ₁.val h; rw [ih l, μ₁.2] at this; exact hb_inl l this.symm
    rw [blockingMove_apply_other μ₁ ((activeDeg2kGraph φ k).ne_of_adj hadj) hne hna hnb hpa hpb, ih l]

/-- Trap start matching on `activeDeg2kGraph φ k`: matches every `a₀ y ↔ b₀ y`, `a₁ y ↔ b₁ y`,
`a₂ y ↔ b₂ y` (mutual rank `(1, 1)`), leaving all clause vertices, `c₂`, and leaves single. -/
def activeDeg2kTrapFun (φ : Formula) (k : ℕ) : VActiveDeg2k φ k → VActiveDeg2k φ k
  | .inl (.a0 y) => .inl (.b0 y)
  | .inl (.b0 y) => .inl (.a0 y)
  | .inl (.a1 y) => .inl (.b1 y)
  | .inl (.b1 y) => .inl (.a1 y)
  | .inl (.a2 y) => .inl (.b2 y)
  | .inl (.b2 y) => .inl (.a2 y)
  | x => x

private theorem activeDeg2kTrapFun_invol (φ : Formula) (k : ℕ) (x : VActiveDeg2k φ k) :
    activeDeg2kTrapFun φ k (activeDeg2kTrapFun φ k x) = x := by
  rcases x with (⟨_, _⟩ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl

def activeDeg2kTrapStart (φ : Formula) (k : ℕ) : Matching (VActiveDeg2k φ k) :=
  ⟨⟨activeDeg2kTrapFun φ k, activeDeg2kTrapFun φ k,
    activeDeg2kTrapFun_invol φ k, activeDeg2kTrapFun_invol φ k⟩,
   activeDeg2kTrapFun_invol φ k⟩

private theorem fin5_involution_fixed {f : Fin 5 → Fin 5} (hinv : ∀ j, f (f j) = j) :
    ∃ j : Fin 5, f j = j := by
  by_contra hno; push_neg at hno
  have hinj : Function.Injective f := Function.LeftInverse.injective hinv
  have hpair : ∀ (a b c d e : Fin 5), a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e → f a = b → False := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde hfab
    have hfba : f b = a := by rw [← hfab, hinv]
    have hfc_ne_a : f c ≠ a := fun h => hbc (hinj (hfba.trans h.symm))
    have hfc_ne_b : f c ≠ b := fun h => hac (hinj (hfab.trans h.symm))
    have hfc_ne_c : f c ≠ c := hno c
    have h5 : ∀ x : Fin 5, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := fun x => by
      have : ({a, b, c, d, e} : Finset (Fin 5)).card = 5 := by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
      have hall : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using this)
      have hx : x ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by rw [hall]; exact Finset.mem_univ x
      simpa [or_assoc] using hx
    rcases h5 (f c) with h | h | h | hcd' | hce'
    · exact hfc_ne_a h
    · exact hfc_ne_b h
    · exact hfc_ne_c h
    · have hfd : f d = c := by rw [← hcd', hinv]
      rcases h5 (f e) with h | h | h | h | h
      · exact hbe (hinj (hfba.trans h.symm))
      · exact hae (hinj (hfab.trans h.symm))
      · exact hde (hinj (hfd.trans h.symm))
      · exact hce (hinj (hcd'.trans h.symm))
      · exact hno e h
    · have hfe : f e = c := by rw [← hce', hinv]
      rcases h5 (f d) with h | h | h | h | h
      · exact hbd (hinj (hfba.trans h.symm))
      · exact had (hinj (hfab.trans h.symm))
      · exact hde.symm (hinj (hfe.trans h.symm))
      · exact hno d h
      · exact hcd (hinj (hce'.trans h.symm))
  have h0 := hno 0
  generalize hx : f 0 = x at h0
  fin_cases x
  · exact h0 rfl
  · exact hpair 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
  · exact hpair 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
  · exact hpair 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
  · exact hpair 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx

private theorem activePortVertex_ne_cl_or_c2 {φ : Formula} {c : ClauseId φ} {j : Fin 5} :
    (∀ c' j', activePortVertex φ c j ≠ some (.cl c' j')) ∧
    (∀ y, activePortVertex φ c j ≠ some (.c2 y)) := by
  refine ⟨fun c' j' h => ?_, fun y h => ?_⟩
  · unfold activePortVertex at h
    split_ifs at h with hj
    cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none => simp [hp] at h
    | some p => rcases p with ⟨z, r⟩; fin_cases r <;> simp [hp] at h
  · unfold activePortVertex at h
    split_ifs at h with hj
    cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none => simp [hp] at h
    | some p => rcases p with ⟨z, r⟩; fin_cases r <;> simp [hp] at h

private theorem activeDeg2k_trap_closed_on_cl {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VActiveDeg2k φ k)}
    (hreach : KReachable (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k
      (activeDeg2kTrapStart φ k) μ)
    (hacc : IsAcceptable (activeDeg2kGraph φ k) μ) (c₀ : ClauseId φ) (j : Fin 5) :
    ∃ j' : Fin 5, μ.val (.inl (.cl c₀ j)) = .inl (.cl c₀ j') := by
  have hpos : ∀ x y, (activeDeg2kGraph φ k).Adj x y → 1 ≤ (activeDeg2kProfile φ hk).rank x y :=
    fun x y h => (activeDeg2kProfile φ hk).rank_pos x y h
  have hnl := kReachable_activeDeg2k_no_leaf hk hreach (fun _ => rfl)
  have ha0 : ∀ y, μ.val (.inl (.a0 y)) = .inl (.b0 y) := fun y =>
    kReachable_preserves_rank_one_edge (by omega) hpos
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank])
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank]) hreach rfl
  have ha1 : ∀ y, μ.val (.inl (.a1 y)) = .inl (.b1 y) := fun y =>
    kReachable_preserves_rank_one_edge (by omega) hpos
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank])
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank]) hreach rfl
  have ha2 : ∀ y, μ.val (.inl (.a2 y)) = .inl (.b2 y) := fun y =>
    kReachable_preserves_rank_one_edge (by omega) hpos
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank])
      (by simp [activeDeg2kProfile, activeDeg2kRank, activeRealRank]) hreach rfl
  rcases hacc (.inl (.cl c₀ j)) with hfix | hadj
  · exact ⟨j, hfix⟩
  · cases hm : μ.val (.inl (.cl c₀ j)) with
    | inr l => have := congrArg μ.val hm; rw [μ.2, hnl l] at this; cases this
    | inl b =>
      rw [hm] at hadj
      cases b with
      | cl c' j' => exact ⟨j', by rcases hadj with ⟨rfl, _⟩; rfl⟩
      | a0 y => have := congrArg μ.val hm; rw [μ.2, ha0 y] at this; cases this
      | a1 y => have := congrArg μ.val hm; rw [μ.2, ha1 y] at this; cases this
      | a2 y => have := congrArg μ.val hm; rw [μ.2, ha2 y] at this; cases this
      | b0 y =>
        have hi := congrArg μ.val (ha0 y); rw [μ.2] at hi
        have := congrArg μ.val hm; rw [μ.2, ← hi] at this; cases this
      | b1 y =>
        have hi := congrArg μ.val (ha1 y); rw [μ.2] at hi
        have := congrArg μ.val hm; rw [μ.2, ← hi] at this; cases this
      | b2 y =>
        have hi := congrArg μ.val (ha2 y); rw [μ.2] at hi
        have := congrArg μ.val hm; rw [μ.2, ← hi] at this; cases this
      | c2 y => exact absurd hadj (activePortVertex_ne_cl_or_c2.2 y)

/-- **Obstruction on `activeDeg2k`**: for every `k ≥ 2` and every 3-SAT formula `φ` with at least
one clause, `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` from `Convergence.WeakProfileDeg2k`
fails `WeakConverges` (from `activeDeg2kTrapStart φ k`, no `k`-stable matching is reachable). -/
theorem not_weakConverges_activeDeg2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConverges (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k := by
  intro hwc
  have hacc0 : IsAcceptable (activeDeg2kGraph φ k) (activeDeg2kTrapStart φ k) := by
    intro x
    rcases x with (⟨_, _⟩ | y | y | y | y | y | y | _) | _ <;>
      (try exact Or.inl rfl) <;> exact Or.inr rfl
  obtain ⟨μ, hreach, hstab⟩ := hwc (activeDeg2kTrapStart φ k) hacc0
  let c₀ : ClauseId φ := Sum.inl ⟨0, hm⟩
  have hcl := activeDeg2k_trap_closed_on_cl hk hreach hstab.1 c₀
  let f : Fin 5 → Fin 5 := fun j => (hcl j).choose
  have hf : ∀ j, μ.val (.inl (.cl c₀ j)) = .inl (.cl c₀ (f j)) := fun j => (hcl j).choose_spec
  have hinv : ∀ j, f (f j) = j := fun j => by
    have := congrArg μ.val (hf j); rw [μ.2, hf (f j)] at this
    exact (ActiveRealV.cl.inj (Sum.inl.inj this)).2.symm
  obtain ⟨j₀, hj₀f⟩ := fin5_involution_fixed hinv
  have hj₀ : μ.val (.inl (.cl c₀ j₀)) = .inl (.cl c₀ j₀) := by rw [hf j₀, hj₀f]
  let p : VActiveDeg2k φ k := .inl (.cl c₀ (fPrev5 j₀))
  let q : VActiveDeg2k φ k := .inl (.cl c₀ j₀)
  have hnxt : fNext5 (fPrev5 j₀) = j₀ := by fin_cases j₀ <;> rfl
  have hadj : (activeDeg2kGraph φ k).Adj p q := ⟨rfl, Or.inl hnxt.symm⟩
  have hne : μ.val p ≠ q := fun h => by
    have := congrArg μ.val h; rw [μ.2, hj₀] at this
    exact fPrev5_ne j₀ (ActiveRealV.cl.inj (Sum.inl.inj this)).2
  have hrpq : (activeDeg2kProfile φ hk).rank p q = 1 := by
    change activeRealRank φ k (.cl c₀ (fPrev5 j₀)) (.cl c₀ j₀) = 1; simp [activeRealRank, hnxt]
  have hrqp : (activeDeg2kProfile φ hk).rank q p = k + 1 := by
    change activeRealRank φ k (.cl c₀ j₀) (.cl c₀ (fPrev5 j₀)) = k + 1
    have h1 : ActiveRealV.cl c₀ (fPrev5 j₀) ≠ .cl c₀ (fNext5 j₀) := fun h => by
      have := (ActiveRealV.cl.inj h).2; fin_cases j₀ <;> simp [fPrev5, fNext5] at this
    simp [activeRealRank, h1, activePortVertex_ne_cl_or_c2.1]
  have hrqq : (activeDeg2kProfile φ hk).rank q (μ.val q) = 2 * k + 1 := by
    rw [hj₀]; change activeRealRank φ k (.cl c₀ j₀) (.cl c₀ j₀) = 2 * k + 1
    have h1 : ActiveRealV.cl c₀ j₀ ≠ .cl c₀ (fNext5 j₀) := fun h =>
      fNext5_ne j₀ (ActiveRealV.cl.inj h).2.symm
    have h3 : ActiveRealV.cl c₀ j₀ ≠ .cl c₀ (fPrev5 j₀) := fun h =>
      fPrev5_ne j₀ (ActiveRealV.cl.inj h).2.symm
    simp [activeRealRank, h1, h3, activePortVertex_ne_cl_or_c2.1]
  have hrpm : k + 1 ≤ (activeDeg2kProfile φ hk).rank p (μ.val p) := by
    obtain ⟨j', hj'⟩ := hcl (fPrev5 j₀); rw [hj']
    change k + 1 ≤ activeRealRank φ k (.cl c₀ (fPrev5 j₀)) (.cl c₀ j')
    have h1 : ActiveRealV.cl c₀ j' ≠ .cl c₀ (fNext5 (fPrev5 j₀)) := by
      rw [hnxt]; intro h; exact hne (hj'.trans (congrArg Sum.inl h))
    simp only [activeRealRank, h1, ↓reduceIte, activePortVertex_ne_cl_or_c2.1]
    split_ifs <;> omega
  exact hstab.2 p q ⟨hadj, hne, by omega, by omega⟩

end ActiveDeg2kTrap

section CleanVDef

open Roommates.Complexity

/-- Vertex set of the `WeakConverges` reduction: 4 reset-gadget vertices `r₀, r₁, r₂, r₃`
plus the vertex set `V φ k = PadV k ⊕ VarV φ ⊕ ClauseV φ` of `Complexity.NPComplete`. -/
abbrev CleanV (φ : Formula) (k : ℕ) := Fin 4 ⊕ V φ k

abbrev mkCln {φ : Formula} {k : ℕ} (i : Fin 4) : CleanV φ k := Sum.inl i
abbrev mkCV {φ : Formula} {k : ℕ} (x : V φ k) : CleanV φ k := Sum.inr x
abbrev mkCPad {φ : Formula} {k : ℕ} (p : PadV k) : CleanV φ k := Sum.inr (mkPad p)
abbrev mkCReal {φ : Formula} {k : ℕ} (r : VarV φ ⊕ ClauseV φ) : CleanV φ k := Sum.inr (Sum.inr r)

theorem card_CleanV_eq (φ : Formula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (CleanV φ k) = 4 * φ.numVars + 12 * φ.clauses.length + 4 * k + 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_V_eq φ k hk]; omega

/-- Split `padP2 φ k` (length `2k`) into `padPb` (length `k - 1`) and `padP2'` (length `k + 1`). -/
def padPb (φ : Formula) (k : ℕ) : List (V φ k) := (padP2 φ k).take (k - 1)
def padP2' (φ : Formula) (k : ℕ) : List (V φ k) := (padP2 φ k).drop (k - 1)

theorem padPb_append_padP2' (φ : Formula) (k : ℕ) :
    padPb φ k ++ padP2' φ k = padP2 φ k := List.take_append_drop _ _

theorem padPb_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (padPb φ k).length = k - 1 := by
  rw [padPb, List.length_take, padP2_length φ hk]; omega

theorem padP2'_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (padP2' φ k).length = k + 1 := by
  rw [padP2', List.length_drop, padP2_length φ hk]; omega

/-- Prefix of `basePref φ hk (Sum.inr r)` before `padP2 φ k`. -/
def realCorePref (φ : Formula) (k : ℕ) : VarV φ ⊕ ClauseV φ → List (V φ k)
  | Sum.inl ⟨v, i, true⟩ =>
    [mkV v i] ++ padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k ++
      [mkV v (cycPrev (two_le_varLen φ v) i)]
  | Sum.inl ⟨v, i, false⟩ =>
    [mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k ++ occW φ k ⟨v, i, false⟩ ++ padP1 φ k ++
      [mkU v i]
  | Sum.inr (c, .d) =>
    [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
      [mkClause c .b] ++ padP1 φ k ++ [mkClause c .c]
  | Sum.inr (c, .b) => [mkClause c .c] ++ padP0 φ k ++ [mkClause c .d] ++ padP1 φ k
  | Sum.inr (c, .c) => [mkClause c .d] ++ padP0 φ k ++ [mkClause c .b] ++ padP1 φ k
  | Sum.inr (c, .w j) =>
    [mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k ++
      [mkVar (portOf φ c j)] ++ padP1 φ k ++ [mkClause c .d]

theorem basePref_real_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r : VarV φ ⊕ ClauseV φ) :
    basePref φ hk (Sum.inr r) = realCorePref φ k r ++ padP2 φ k := by
  rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
  · cases b <;> rfl
  · cases nd <;> rfl

/-- Pad-only prefix of `basePref φ hk (Sum.inl p)` before `allReals φ k`. -/
def padOnlyPref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) : List (V φ k) :=
  [mkPad (padMate p)] ++ padTourWin φ hk p ++
    (padList φ k).filter (fun z =>
      decide (z ≠ mkPad p) && decide (z ≠ mkPad (padMate p)) &&
        !memB z (padTourWin φ hk p))

theorem basePref_pad_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    basePref φ hk (Sum.inl p) = padOnlyPref φ hk p ++ allReals φ k := rfl

def cP0 (φ : Formula) (k : ℕ) : List (CleanV φ k) := (padP0 φ k).map mkCV
def cP1 (φ : Formula) (k : ℕ) : List (CleanV φ k) := (padP1 φ k).map mkCV
def cP2 (φ : Formula) (k : ℕ) : List (CleanV φ k) := (padP2 φ k).map mkCV
def cPb (φ : Formula) (k : ℕ) : List (CleanV φ k) := (padPb φ k).map mkCV
def cP2' (φ : Formula) (k : ℕ) : List (CleanV φ k) := (padP2' φ k).map mkCV
def cReals (φ : Formula) (k : ℕ) : List (CleanV φ k) := (allReals φ k).map mkCV
def allCln {φ : Formula} {k : ℕ} : List (CleanV φ k) := [mkCln 0, mkCln 1, mkCln 2, mkCln 3]
def allCleanV (φ : Formula) (k : ℕ) : List (CleanV φ k) := allCln ++ (allV φ k).map mkCV

/-- Base preference lists for `CleanV φ k`: chorded `C₄` cleaner `r₀..r₃`, `NPComplete` pads,
and wrapped real vertices `[r₀] ++ pb ++ core(r) ++ [r₁] ++ p2'`. -/
def cleanBasePref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : CleanV φ k → List (CleanV φ k)
  | Sum.inl ⟨0, _⟩ => [mkCln 1, mkCln 2] ++ cP0 φ k ++ [mkCln 3] ++ cP1 φ k ++ cReals φ k ++ cP2 φ k
  | Sum.inl ⟨1, _⟩ => [mkCln 2] ++ cP0 φ k ++ cReals φ k ++ cP1 φ k ++ [mkCln 0] ++ cP2 φ k
  | Sum.inl ⟨2, _⟩ => [mkCln 3] ++ cP0 φ k ++ [mkCln 0] ++ cP1 φ k ++ [mkCln 1] ++ cP2 φ k
  | Sum.inl ⟨3, _⟩ => [mkCln 0] ++ cP0 φ k ++ [mkCln 2] ++ cP1 φ k ++ cP2 φ k
  | Sum.inr (Sum.inl p) => (padOnlyPref φ hk p).map mkCV ++ allCln ++ cReals φ k
  | Sum.inr (Sum.inr r) => [mkCln 0] ++ cPb φ k ++ (realCorePref φ k r).map mkCV ++ [mkCln 1] ++ cP2' φ k

private theorem nodup_cln_append_v {φ : Formula} {k : ℕ} {lc : List (Fin 4)} {lv : List (V φ k)}
    (hc : lc.Nodup) (hv : lv.Nodup) : (lc.map mkCln ++ lv.map mkCV).Nodup := by
  rw [List.nodup_append]
  refine ⟨hc.map Sum.inl_injective, hv.map Sum.inr_injective, ?_⟩
  intro a ha b hb heq; subst heq
  rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hb with ⟨_, _, h⟩; cases h

private theorem cleanBasePref_perm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ∀ x : V φ k, match x with
      | Sum.inl p => (cleanBasePref φ hk (mkCV (Sum.inl p))).Perm
          (([0, 1, 2, 3] : List (Fin 4)).map mkCln ++ (basePref φ hk (Sum.inl p)).map mkCV)
      | Sum.inr r => (cleanBasePref φ hk (mkCV (Sum.inr r))).Perm
          (([0, 1] : List (Fin 4)).map mkCln ++ (basePref φ hk (Sum.inr r)).map mkCV) := by
  intro x
  cases x with
  | inl p =>
    simp only [cleanBasePref, basePref_pad_eq, List.map_append, allCln, cReals, List.map_cons, List.map_nil]
    exact (List.perm_append_comm.append_right _).trans (by simp)
  | inr r =>
    simp only [cleanBasePref, basePref_real_eq, ← padPb_append_padP2', List.map_append, cPb, cP2',
      List.map_cons, List.map_nil]
    have pA : ((padPb φ k).map mkCV ++ (realCorePref φ k r).map mkCV).Perm
        ((realCorePref φ k r).map mkCV ++ (padPb φ k).map mkCV) := List.perm_append_comm
    have pB : (([mkCln 0] ++ ((padPb φ k).map mkCV ++ (realCorePref φ k r).map mkCV)) ++
        ([mkCln 1] ++ (padP2' φ k).map mkCV)).Perm
        (([mkCln 0] ++ [mkCln 1]) ++ (((padPb φ k).map mkCV ++ (realCorePref φ k r).map mkCV) ++
        (padP2' φ k).map mkCV)) := by
      simpa [List.append_assoc] using
        ((List.Perm.refl [mkCln 0]).append
          ((List.perm_append_comm (l₁ := (padPb φ k).map mkCV ++ (realCorePref φ k r).map mkCV)
            (l₂ := [mkCln 1])).append_right ((padP2' φ k).map mkCV)))
    have pC : (((padPb φ k).map mkCV ++ (realCorePref φ k r).map mkCV) ++ (padP2' φ k).map mkCV).Perm
        ((realCorePref φ k r).map mkCV ++ ((padPb φ k).map mkCV ++ (padP2' φ k).map mkCV)) := by
      simpa [List.append_assoc] using pA.append_right ((padP2' φ k).map mkCV)
    simpa [List.append_assoc] using pB.trans ((List.Perm.refl _).append pC)

private def clnPermList (φ : Formula) (k : ℕ) : Fin 4 → List (CleanV φ k)
  | ⟨0, _⟩ => ([1, 2, 3] : List (Fin 4)).map mkCln ++ (padList φ k ++ allReals φ k).map mkCV
  | ⟨1, _⟩ => ([2, 0] : List (Fin 4)).map mkCln ++ (padList φ k ++ allReals φ k).map mkCV
  | ⟨2, _⟩ => ([3, 0, 1] : List (Fin 4)).map mkCln ++ (padList φ k).map mkCV
  | ⟨3, _⟩ => ([0, 2] : List (Fin 4)).map mkCln ++ (padList φ k).map mkCV

private theorem cleanBasePref_cln_perm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ∀ i : Fin 4, (cleanBasePref φ hk (mkCln i)).Perm (clnPermList φ k i)
  | ⟨0, _⟩ => by
    have hp : (padList φ k).map (@mkCV φ k) = cP0 φ k ++ cP1 φ k ++ cP2 φ k := by
      rw [← padP_append φ k]; simp [cP0, cP1, cP2, List.map_append]
    simp only [cleanBasePref, clnPermList, List.map_append, hp, cReals, List.map_cons, List.map_nil]
    have h1 : (cP0 φ k ++ [mkCln 3]).Perm ([mkCln 3] ++ cP0 φ k) := List.perm_append_comm
    have h2 : (cReals φ k ++ cP2 φ k).Perm (cP2 φ k ++ cReals φ k) := List.perm_append_comm
    have s1 := ((List.Perm.refl [mkCln 1, mkCln 2]).append h1).append_right (cP1 φ k ++ cReals φ k ++ cP2 φ k)
    have s2 := (List.Perm.refl ([mkCln 1, mkCln 2, mkCln 3] ++ cP0 φ k ++ cP1 φ k)).append h2
    have t1 : (mkCln 1 :: mkCln 2 :: (cP0 φ k ++ mkCln 3 :: (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))).Perm
        (mkCln 1 :: mkCln 2 :: mkCln 3 :: (cP0 φ k ++ (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using s1
    have t2 : (mkCln 1 :: mkCln 2 :: mkCln 3 :: (cP0 φ k ++ (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))).Perm
        (mkCln 1 :: mkCln 2 :: mkCln 3 :: (cP0 φ k ++ (cP1 φ k ++ (cP2 φ k ++ cReals φ k)))) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using s2
    simpa [List.append_assoc] using t1.trans t2
  | ⟨1, _⟩ => by
    have hp : (padList φ k).map (@mkCV φ k) = cP0 φ k ++ cP1 φ k ++ cP2 φ k := by
      rw [← padP_append φ k]; simp [cP0, cP1, cP2, List.map_append]
    simp only [cleanBasePref, clnPermList, List.map_append, hp, cReals, List.map_cons, List.map_nil]
    have h1 : (cP0 φ k ++ cReals φ k ++ cP1 φ k ++ [mkCln 0]).Perm
        ([mkCln 0] ++ (cP0 φ k ++ cReals φ k ++ cP1 φ k)) := List.perm_append_comm
    have h2 : (cReals φ k ++ cP1 φ k).Perm (cP1 φ k ++ cReals φ k) := List.perm_append_comm
    have h3 : (cReals φ k ++ cP2 φ k).Perm (cP2 φ k ++ cReals φ k) := List.perm_append_comm
    have s1 := ((List.Perm.refl [mkCln 2]).append h1).append_right (cP2 φ k)
    have s2 := ((List.Perm.refl ([mkCln 2, mkCln 0] ++ cP0 φ k)).append h2).append_right (cP2 φ k)
    have s3 := (List.Perm.refl ([mkCln 2, mkCln 0] ++ cP0 φ k ++ cP1 φ k)).append h3
    have t1 : (mkCln 2 :: (cP0 φ k ++ (cReals φ k ++ (cP1 φ k ++ mkCln 0 :: cP2 φ k)))).Perm
        (mkCln 2 :: mkCln 0 :: (cP0 φ k ++ (cReals φ k ++ (cP1 φ k ++ cP2 φ k)))) := by
      simpa [List.append_assoc] using s1
    have t2 : (mkCln 2 :: mkCln 0 :: (cP0 φ k ++ (cReals φ k ++ (cP1 φ k ++ cP2 φ k)))).Perm
        (mkCln 2 :: mkCln 0 :: (cP0 φ k ++ (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))) := by
      simpa [List.append_assoc] using s2
    have t3 : (mkCln 2 :: mkCln 0 :: (cP0 φ k ++ (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))).Perm
        (mkCln 2 :: mkCln 0 :: (cP0 φ k ++ (cP1 φ k ++ (cP2 φ k ++ cReals φ k)))) := by
      simpa [List.append_assoc] using s3
    simpa [List.append_assoc] using (t1.trans t2).trans t3
  | ⟨2, _⟩ => by
    have hp : (padList φ k).map (@mkCV φ k) = cP0 φ k ++ cP1 φ k ++ cP2 φ k := by
      rw [← padP_append φ k]; simp [cP0, cP1, cP2, List.map_append]
    simp only [cleanBasePref, clnPermList, hp, List.map_cons, List.map_nil]
    have h1 : (cP0 φ k ++ [mkCln 0]).Perm ([mkCln 0] ++ cP0 φ k) := List.perm_append_comm
    have h2 : ((cP0 φ k ++ cP1 φ k) ++ [mkCln 1]).Perm ([mkCln 1] ++ (cP0 φ k ++ cP1 φ k)) := List.perm_append_comm
    have s1 := ((List.Perm.refl [mkCln 3]).append h1).append_right (cP1 φ k ++ [mkCln 1] ++ cP2 φ k)
    have s2 := ((List.Perm.refl [mkCln 3, mkCln 0]).append h2).append_right (cP2 φ k)
    have t1 : (mkCln 3 :: (cP0 φ k ++ mkCln 0 :: (cP1 φ k ++ mkCln 1 :: cP2 φ k))).Perm
        (mkCln 3 :: mkCln 0 :: (cP0 φ k ++ (cP1 φ k ++ mkCln 1 :: cP2 φ k))) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using s1
    have t2 : (mkCln 3 :: mkCln 0 :: (cP0 φ k ++ (cP1 φ k ++ mkCln 1 :: cP2 φ k))).Perm
        (mkCln 3 :: mkCln 0 :: mkCln 1 :: (cP0 φ k ++ (cP1 φ k ++ cP2 φ k))) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using s2
    simpa [List.append_assoc] using t1.trans t2
  | ⟨3, _⟩ => by
    have hp : (padList φ k).map (@mkCV φ k) = cP0 φ k ++ cP1 φ k ++ cP2 φ k := by
      rw [← padP_append φ k]; simp [cP0, cP1, cP2, List.map_append]
    simp only [cleanBasePref, clnPermList, hp, List.map_cons, List.map_nil]
    have h1 : (cP0 φ k ++ [mkCln 2]).Perm ([mkCln 2] ++ cP0 φ k) := List.perm_append_comm
    have s1 := ((List.Perm.refl [mkCln 0]).append h1).append_right (cP1 φ k ++ cP2 φ k)
    simpa only [List.append_assoc] using s1

theorem cleanBasePref_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CleanV φ k) :
    (cleanBasePref φ hk x).Nodup := by
  have hpr : (padList φ k ++ allReals φ k).Nodup := by
    rw [List.nodup_append]
    refine ⟨padList_nodup φ k, allReals_nodup φ k, fun a ha b hb heq => ?_⟩
    subst heq; obtain ⟨p, rfl⟩ := (mem_padList_iff φ k a).mp ha
    exact (mem_allReals_iff φ k (mkPad p)).mp hb p rfl
  rcases x with i | x
  · refine (cleanBasePref_cln_perm φ hk i).symm.nodup ?_
    match i with
    | ⟨0, _⟩ => exact nodup_cln_append_v (by decide) hpr
    | ⟨1, _⟩ => exact nodup_cln_append_v (by decide) hpr
    | ⟨2, _⟩ => exact nodup_cln_append_v (by decide) (padList_nodup φ k)
    | ⟨3, _⟩ => exact nodup_cln_append_v (by decide) (padList_nodup φ k)
  · cases x with
    | inl p =>
      exact (cleanBasePref_perm φ hk (Sum.inl p)).symm.nodup
        (nodup_cln_append_v (by decide) (basePref_nodup φ hk (Sum.inl p)))
    | inr r =>
      exact (cleanBasePref_perm φ hk (Sum.inr r)).symm.nodup
        (nodup_cln_append_v (by decide) (basePref_nodup φ hk (Sum.inr r)))

theorem mem_cleanBasePref_v_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) (y : CleanV φ k) :
    y ∈ cleanBasePref φ hk (mkCV x) ↔ match x with
      | Sum.inl p => y ∈ ([0, 1, 2, 3] : List (Fin 4)).map mkCln ∨ ∃ z ∈ basePref φ hk (Sum.inl p), y = mkCV z
      | Sum.inr r => y ∈ ([0, 1] : List (Fin 4)).map mkCln ∨ ∃ z ∈ basePref φ hk (Sum.inr r), y = mkCV z := by
  cases x with
  | inl p =>
    rw [(cleanBasePref_perm φ hk (Sum.inl p)).mem_iff, List.mem_append]
    exact or_congr_right (by rw [List.mem_map]; exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩)
  | inr r =>
    rw [(cleanBasePref_perm φ hk (Sum.inr r)).mem_iff, List.mem_append]
    exact or_congr_right (by rw [List.mem_map]; exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩)

theorem not_mem_cleanBasePref_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CleanV φ k) :
    x ∉ cleanBasePref φ hk x := by
  rcases x with i | x
  · rw [(cleanBasePref_cln_perm φ hk i).mem_iff]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [clnPermList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false, mkCln, mkCV, Sum.inl.injEq, reduceCtorEq, and_false, exists_false]
      rintro ⟨a, ha, rfl⟩; simp [Fin.ext_iff] at ha
  · rw [mem_cleanBasePref_v_iff]
    cases x with
    | inl p =>
      rintro (h | ⟨z, hz, heq⟩)
      · simp [mkCln] at h
      · exact not_mem_basePref_self φ hk (Sum.inl p) (Sum.inr.inj heq ▸ hz)
    | inr r =>
      rintro (h | ⟨z, hz, heq⟩)
      · simp [mkCln] at h
      · exact not_mem_basePref_self φ hk (Sum.inr r) (Sum.inr.inj heq ▸ hz)

private theorem mem_cln_append_v_iff {φ : Formula} {k : ℕ} {lc : List (Fin 4)} {lv : List (V φ k)}
    (j : Fin 4) : mkCln j ∈ lc.map (@mkCln φ k) ++ lv.map (@mkCV φ k) ↔ j ∈ lc := by
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨a, ha, heq⟩ | ⟨_, _, heq⟩)
    · exact Sum.inl.inj heq ▸ ha
    · cases heq
  · exact fun hj => Or.inl ⟨j, hj, rfl⟩

private theorem mem_clnPermList_cln_iff (φ : Formula) (k : ℕ) (i j : Fin 4) :
    mkCln j ∈ clnPermList φ k i ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 1 ∧ (j = 2 ∨ j = 0)) ∨
      (i = 2 ∧ (j = 3 ∨ j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by
  fin_cases i <;> dsimp only [clnPermList] <;> rw [mem_cln_append_v_iff] <;> fin_cases j <;> decide

theorem mem_cleanBasePref_symm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {x y : CleanV φ k}
    (h : y ∈ cleanBasePref φ hk x) : x ∈ cleanBasePref φ hk y := by
  rcases x with i | (p | r) <;> rcases y with j | (q | s)
  · rw [(cleanBasePref_cln_perm φ hk i).mem_iff, mem_clnPermList_cln_iff] at h
    rw [(cleanBasePref_cln_perm φ hk j).mem_iff, mem_clnPermList_cln_iff]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [mem_cleanBasePref_v_iff]; left; fin_cases i <;> simp [mkCln]
  · rw [(cleanBasePref_cln_perm φ hk i).mem_iff] at h
    match i with
    | ⟨0, _⟩ => rw [mem_cleanBasePref_v_iff]; left; simp [mkCln]
    | ⟨1, _⟩ => rw [mem_cleanBasePref_v_iff]; left; simp [mkCln]
    | ⟨2, _⟩ =>
      simp only [clnPermList, List.mem_append, List.mem_map, mkCln, mkCV, reduceCtorEq,
        and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right] at h
      obtain ⟨p, hp⟩ := (mem_padList_iff φ k (Sum.inr s)).mp h; cases hp
    | ⟨3, _⟩ =>
      simp only [clnPermList, List.mem_append, List.mem_map, mkCln, mkCV, reduceCtorEq,
        and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right] at h
      obtain ⟨p, hp⟩ := (mem_padList_iff φ k (Sum.inr s)).mp h; cases hp
  · rw [(cleanBasePref_cln_perm φ hk j).mem_iff]
    have hp : mkPad p ∈ padList φ k := (mem_padList_iff φ k (mkPad p)).mpr ⟨p, rfl⟩
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => exact List.mem_append_right _ (List.mem_map.mpr ⟨mkPad p, List.mem_append_left _ hp, rfl⟩)
    | ⟨2, _⟩ | ⟨3, _⟩ => exact List.mem_append_right _ (List.mem_map.mpr ⟨mkPad p, hp, rfl⟩)
  · rw [mem_cleanBasePref_v_iff] at h ⊢
    rcases h with hc | ⟨z, hz, heq⟩
    · simp [mkCln] at hc
    · right; exact ⟨mkPad p, mem_basePref_symm φ hk (Sum.inr.inj heq ▸ hz), rfl⟩
  · rw [mem_cleanBasePref_v_iff] at h ⊢
    rcases h with hc | ⟨z, hz, heq⟩
    · simp [mkCln] at hc
    · right; exact ⟨mkPad p, mem_basePref_symm φ hk (Sum.inr.inj heq ▸ hz), rfl⟩
  · rw [mem_cleanBasePref_v_iff] at h
    rcases h with hc | ⟨_, _, heq⟩
    · rw [(cleanBasePref_cln_perm φ hk j).mem_iff]
      have hr : (Sum.inr r : V φ k) ∈ allReals φ k := (mem_allReals_iff φ k _).mpr (fun p hp => by cases hp)
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ => exact List.mem_append_right _ (List.mem_map.mpr ⟨Sum.inr r, List.mem_append_right _ hr, rfl⟩)
      | ⟨2, _⟩ | ⟨3, _⟩ => simp [mkCln] at hc
    · cases heq
  · rw [mem_cleanBasePref_v_iff] at h ⊢
    rcases h with hc | ⟨z, hz, heq⟩
    · simp [mkCln] at hc
    · right; exact ⟨Sum.inr r, mem_basePref_symm φ hk (Sum.inr.inj heq ▸ hz), rfl⟩
  · rw [mem_cleanBasePref_v_iff] at h ⊢
    rcases h with hc | ⟨z, hz, heq⟩
    · simp [mkCln] at hc
    · right; exact ⟨Sum.inr r, mem_basePref_symm φ hk (Sum.inr.inj heq ▸ hz), rfl⟩

instance instDecidableEqVarV (φ : Formula) : DecidableEq (VarV φ) := Sigma.instDecidableEqSigma

/-- Incomplete-list graph and strict profile for `CleanV φ k`. -/
abbrev cleanGraphInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (CleanV φ k) :=
  listGraph (cleanBasePref φ hk) (not_mem_cleanBasePref_self φ hk) (fun _ _ => mem_cleanBasePref_symm φ hk)

instance instDecidableRelCleanGraphInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (cleanGraphInc φ hk).Adj :=
  listGraphDecidable (cleanBasePref φ hk) (not_mem_cleanBasePref_self φ hk)
    (fun _ _ => mem_cleanBasePref_symm φ hk)

instance instDecidableRelTopCleanV (φ : Formula) (k : ℕ) :
    DecidableRel (⊤ : SimpleGraph (CleanV φ k)).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y))

def cleanProfileInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (cleanGraphInc φ hk) :=
  listProfile (cleanBasePref φ hk) (cleanBasePref_nodup φ hk)
    (not_mem_cleanBasePref_self φ hk) (fun _ _ => mem_cleanBasePref_symm φ hk)

/-- Completed preference lists and strict profile on `⊤ : SimpleGraph (CleanV φ k)` (`K_N`). -/
def cleanPrefComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CleanV φ k) : List (CleanV φ k) :=
  cleanBasePref φ hk x ++ (allCleanV φ k).filter fun z =>
    decide (z ≠ x) && !memB z (cleanBasePref φ hk x)

theorem allCleanV_nodup (φ : Formula) (k : ℕ) : (allCleanV φ k).Nodup :=
  nodup_cln_append_v (lc := [0, 1, 2, 3]) (by decide) (allV_nodup φ k)

theorem mem_allCleanV (φ : Formula) (k : ℕ) (z : CleanV φ k) : z ∈ allCleanV φ k := by
  rcases z with i | v
  · exact List.mem_append_left _ (by fin_cases i <;> simp [allCln, mkCln])
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, mem_allV φ k v, rfl⟩)

private theorem not_memB_iff {α : Type*} [DecidableEq α] {a : α} {l : List α} :
    (!memB a l) = true ↔ a ∉ l := by
  simp only [memB, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  exact ⟨fun h hm => h a hm rfl, fun h x hx heq => h (heq ▸ hx)⟩

theorem cleanPrefComp_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CleanV φ k) :
    (cleanPrefComp φ hk x).Nodup := by
  unfold cleanPrefComp
  rw [List.nodup_append]
  refine ⟨cleanBasePref_nodup φ hk x, (allCleanV_nodup φ k).filter _, fun a ha b hb heq => ?_⟩
  subst heq
  rw [List.mem_filter] at hb
  exact not_memB_iff.mp (Bool.and_eq_true_iff.mp hb.2).2 ha

theorem not_mem_cleanPrefComp_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CleanV φ k) :
    x ∉ cleanPrefComp φ hk x := by
  unfold cleanPrefComp; rw [List.mem_append]; rintro (h | h)
  · exact not_mem_cleanBasePref_self φ hk x h
  · rw [List.mem_filter] at h; exact absurd rfl (of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).1)

theorem mem_cleanPrefComp_of_ne (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x y : CleanV φ k) (hne : y ≠ x) :
    y ∈ cleanPrefComp φ hk x := by
  unfold cleanPrefComp; rw [List.mem_append]
  by_cases h : y ∈ cleanBasePref φ hk x
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mpr ⟨mem_allCleanV φ k y,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, not_memB_iff.mpr h⟩⟩)

def cleanProfileComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (⊤ : SimpleGraph (CleanV φ k)) :=
  completeListProfile (cleanPrefComp φ hk) (cleanPrefComp_nodup φ hk)
    (not_mem_cleanPrefComp_self φ hk) (mem_cleanPrefComp_of_ne φ hk)

noncomputable def cleanCompleteProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    CompleteProfile (Fintype.card (CleanV φ k)) :=
  graphProfileTopToComplete (cleanProfileComp φ hk) (Fintype.equivFin (CleanV φ k)).symm

end CleanVDef

/-! ## Section 3: Unified Rank Properties and Soundness (`CleanExt`) -/

section CleanSoundness

open Roommates.Complexity

/-- Any irreflexive, symmetric preference list extending `cleanBasePref φ hk` as a prefix.
Instantiated for both `cleanBasePref` (incomplete) and `cleanPrefComp` (complete `K_N`). -/
structure CleanExt (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (pref : CleanV φ k → List (CleanV φ k)) : Prop where
  irrefl : ∀ x, x ∉ pref x
  symm : ∀ x y, y ∈ pref x → x ∈ pref y
  extends_base : ∀ x, ∃ tail, pref x = cleanBasePref φ hk x ++ tail

theorem cleanExt_base (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    CleanExt φ hk (cleanBasePref φ hk) where
  irrefl := not_mem_cleanBasePref_self φ hk
  symm _ _ := mem_cleanBasePref_symm φ hk
  extends_base x := ⟨[], by simp⟩

theorem cleanExt_comp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    CleanExt φ hk (cleanPrefComp φ hk) where
  irrefl := not_mem_cleanPrefComp_self φ hk
  symm x y h := by
    have hne : x ≠ y := fun heq => not_mem_cleanPrefComp_self φ hk x (heq ▸ h)
    exact mem_cleanPrefComp_of_ne φ hk y x hne
  extends_base x := ⟨(allCleanV φ k).filter fun z =>
    decide (z ≠ x) && !memB z (cleanBasePref φ hk x), rfl⟩

private def posOf {α : Type*} [DecidableEq α] (l : List α) (a : α) : ℕ := l.idxOf a

private theorem posOf_append_left {α : Type*} [DecidableEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∈ l₁) : posOf (l₁ ++ l₂) a = posOf l₁ a :=
  idxOf_append_left h

private theorem posOf_append_right {α : Type*} [DecidableEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∉ l₁) : posOf (l₁ ++ l₂) a = l₁.length + posOf l₂ a :=
  idxOf_append_right h

private theorem le_posOf_of_notMem_left {α : Type*} [DecidableEq α] {b : α} {l₁ l₂ : List α}
    (h : b ∉ l₁) : l₁.length ≤ posOf (l₁ ++ l₂) b :=
  le_idxOf_of_notMem_left h

private theorem posOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ (l : List α) (a : α), posOf (l.map f) (f a) = posOf l a
  | [], _ => rfl
  | b :: l, a => by
    simp only [posOf, List.map_cons, List.idxOf_cons]
    by_cases h : b = a
    · subst h; simp
    · have hne : f b ≠ f a := fun heq => h (hf heq)
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
      exact posOf_map_inj hf l a

private theorem listRank_decEq_congr {α : Type*} {d₁ d₂ : DecidableEq α}
    (pref : α → List α) (x y : α) :
    @listRank α d₁ pref x y = @listRank α d₂ pref x y := by
  cases Subsingleton.elim d₁ d₂; rfl

theorem cleanExt_mem_of_mem_base {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x y : CleanV φ k} (h : y ∈ cleanBasePref φ hk x) : y ∈ pref x := by
  obtain ⟨tail, htail⟩ := he.extends_base x
  rw [htail]; exact List.mem_append_left _ h

theorem cleanExt_rank_of_mem_base {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x y : CleanV φ k} (h : y ∈ cleanBasePref φ hk x) :
    listRank pref x y = posOf (cleanBasePref φ hk x) y + 1 := by
  rw [listRank_of_mem pref he.irrefl (cleanExt_mem_of_mem_base he h)]
  obtain ⟨tail, htail⟩ := he.extends_base x
  change posOf (pref x) y + 1 = posOf (cleanBasePref φ hk x) y + 1
  rw [htail, posOf_append_left h]

theorem cleanExt_rank_ge_of_not_mem_base {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x y : CleanV φ k} (hacc : y = x ∨ y ∈ pref x) (hnot : y ∉ cleanBasePref φ hk x) :
    (cleanBasePref φ hk x).length + 1 ≤ listRank pref x y := by
  obtain ⟨tail, htail⟩ := he.extends_base x
  rcases hacc with rfl | hmem
  · rw [listRank_self, htail, List.length_append]; omega
  · rw [listRank_of_mem pref he.irrefl hmem]
    change (cleanBasePref φ hk x).length + 1 ≤ posOf (pref x) y + 1
    rw [htail]; have := le_posOf_of_notMem_left (l₂ := tail) hnot; omega

private theorem mem_padOnlyPref_of_ne (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k}
    (hne : q ≠ p) : mkPad q ∈ padOnlyPref φ hk p := by
  unfold padOnlyPref
  by_cases hm : q = padMate p
  · subst hm; simp
  · by_cases hw : mkPad q ∈ padTourWin φ hk p
    · exact List.mem_append_left _ (List.mem_append_right _ hw)
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_padList_iff φ k _).mpr ⟨q, rfl⟩, ?_⟩)
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (fun h => hne (Sum.inl.inj h)),
           decide_eq_true (fun h => hm (Sum.inl.inj h))⟩,
         not_memB_iff.mpr hw⟩

private theorem padOnlyPref_mem_isPad (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p : PadV k} {z : V φ k}
    (hz : z ∈ padOnlyPref φ hk p) : ∃ q : PadV k, q ≠ p ∧ z = mkPad q := by
  unfold padOnlyPref at hz
  simp only [List.mem_append, List.mem_singleton, List.mem_filter] at hz
  rcases hz with (rfl | hw) | ⟨hl, hf⟩
  · exact ⟨padMate p, padMate_ne p, rfl⟩
  · have hne : z ≠ mkPad p := fun h => padTourWin_not_mem_self φ hk p (h ▸ hw)
    simp only [padTourWin, List.mem_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact ⟨_, fun h => hne (congrArg mkPad h), rfl⟩
  · obtain ⟨q, rfl⟩ := (mem_padList_iff φ k z).mp hl
    have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
    exact ⟨q, fun h => of_decide_eq_true h1 (congrArg mkPad h), rfl⟩

theorem cleanExt_pad_rank_eq {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {p q : PadV k} (hne : q ≠ p) :
    listRank pref (mkCV (mkPad p)) (mkCV (mkPad q)) =
      (profileInc φ hk).rank (mkPad p) (mkPad q) := by
  have hpo : mkPad q ∈ padOnlyPref φ hk p := mem_padOnlyPref_of_ne φ hk hne
  have hm1 : mkCV (mkPad q) ∈ cleanBasePref φ hk (mkCV (mkPad p)) := by
    simp only [cleanBasePref]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hpo, rfl⟩))
  have hm2 : mkPad q ∈ basePref φ hk (mkPad p) := by
    change mkPad q ∈ padOnlyPref φ hk p ++ allReals φ k; exact List.mem_append_left _ hpo
  have hr2 : (profileInc φ hk).rank (mkPad p) (mkPad q) =
      listRank (basePref φ hk) (mkPad p) (mkPad q) := by
    simp only [profileInc, listProfile_rank]
  rw [hr2, cleanExt_rank_of_mem_base he hm1, listRank_of_mem _ (not_mem_basePref_self φ hk) hm2]
  change posOf (cleanBasePref φ hk (mkCV (mkPad p))) (mkCV (mkPad q)) + 1 =
    posOf (basePref φ hk (mkPad p)) (mkPad q) + 1
  have hcb : cleanBasePref φ hk (mkCV (mkPad p)) =
      (padOnlyPref φ hk p).map mkCV ++ (allCln ++ cReals φ k) := by
    simp [cleanBasePref, List.append_assoc]
  rw [hcb, posOf_append_left (List.mem_map.mpr ⟨_, hpo, rfl⟩),
    posOf_map_inj (f := @mkCV φ k) Sum.inr_injective]
  have hbp : basePref φ hk (mkPad p) = padOnlyPref φ hk p ++ allReals φ k := rfl
  rw [hbp, posOf_append_left hpo]

theorem cleanExt_pad_top_k {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (p : PadV k) (y : CleanV φ k) (hmem : y ∈ pref (mkCV (mkPad p)))
    (hne_mate : y ≠ mkCV (mkPad (padMate p)))
    (hle : listRank pref (mkCV (mkPad p)) y ≤ k) :
    ∃ q : PadV k, y = mkCV (mkPad q) ∧
      k < listRank pref (mkCV (mkPad q)) (mkCV (mkPad p)) := by
  have hlen : k ≤ (padOnlyPref φ hk p).length := by
    have htw := padTourWin_length φ hk p
    simp only [padOnlyPref, List.length_append, List.length_singleton]; omega
  obtain ⟨tail, htail⟩ := he.extends_base (mkCV (mkPad p))
  have hpo_mem : y ∈ (padOnlyPref φ hk p).map (@mkCV φ k) := by
    by_contra hnot
    rw [listRank_of_mem pref he.irrefl hmem] at hle
    change posOf (pref (mkCV (mkPad p))) y + 1 ≤ k at hle
    rw [htail] at hle
    have hsplit : cleanBasePref φ hk (mkCV (mkPad p)) ++ tail =
        (padOnlyPref φ hk p).map mkCV ++ (allCln ++ cReals φ k ++ tail) := by
      simp [cleanBasePref, List.append_assoc]
    rw [hsplit] at hle
    have hge := le_posOf_of_notMem_left (l₂ := allCln ++ cReals φ k ++ tail) hnot
    rw [List.length_map] at hge; omega
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hpo_mem
  obtain ⟨q, hqne, rfl⟩ := padOnlyPref_mem_isPad φ hk hz
  have hr := cleanExt_pad_rank_eq he hqne
  have hvr := validRank_profileInc φ hk
  have hadj : (graphInc φ hk).Adj (mkPad p) (mkPad q) := by
    change mkPad q ∈ basePref φ hk (mkPad p)
    exact List.mem_append_left _ hz
  obtain ⟨q', hq'eq, hq'gt⟩ := hvr.pad_top_k p (mkPad q) hadj
    (fun h => hne_mate (congrArg mkCV h)) (by rw [← hr]; exact hle)
  have hqq : q' = q := Sum.inl.inj hq'eq.symm
  rw [hqq] at hq'gt
  exact ⟨q, rfl, by rw [cleanExt_pad_rank_eq he hqne.symm]; exact hq'gt⟩

private theorem clean_card_pair_bound {α : Type*} [DecidableEq α]
    (D G : Finset α) (f : α → α) (hinv : ∀ x ∈ D, f (f x) = x)
    (hcover : ∀ x ∈ D, x ∈ G ∨ f x ∈ G) : D.card ≤ 2 * G.card := by
  calc D.card ≤ (G ∪ G.image f).card := Finset.card_le_card fun x hx =>
        (hcover x hx).elim (Finset.mem_union_left _) fun h =>
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f x, h, hinv x hx⟩)
    _ ≤ G.card + (G.image f).card := Finset.card_union_le _ _
    _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * G.card := (Nat.two_mul _).symm

/-- Pad containment needs only acceptability and absence of pad-mate `k`-blocking pairs. -/
theorem clean_pad_containment_of_no_mate_block {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)}
    (hacc : IsAcceptable (listGraph pref he.irrefl he.symm) μ)
    (hnomate : ∀ p : PadV k,
      ¬ IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ
          (mkCPad p) (mkCPad (padMate p))) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkCPad p) = mkCPad q := by  classical
  let D : Finset (PadV k) := Finset.univ.filter fun p => μ.val (mkCPad p) ≠ mkCPad (padMate p)
  let Good : Finset (PadV k) := D.filter fun p => listRank pref (mkCPad p) (μ.val (mkCPad p)) ≤ k
  have hmate_adj : ∀ p : PadV k, (listGraph pref he.irrefl he.symm).Adj (mkCPad p) (mkCPad (padMate p)) := fun p =>
    cleanExt_mem_of_mem_base he (by simp [cleanBasePref, padOnlyPref])
  have hmate_rank : ∀ p : PadV k, listRank pref (mkCPad p) (mkCPad (padMate p)) = 1 := fun p => by
    rw [cleanExt_pad_rank_eq he (padMate_ne p)]; exact (validRank_profileInc φ hk).pad_mate_rank p
  have hself_gt : ∀ p : PadV k, k < listRank pref (mkCPad p) (mkCPad p) := fun p => by
    have hge := cleanExt_rank_ge_of_not_mem_base he (x := mkCPad p) (y := mkCPad p)
      (Or.inl rfl) (not_mem_cleanBasePref_self φ hk _)
    have htw := padTourWin_length φ hk p
    simp only [cleanBasePref, padOnlyPref, List.length_append, List.length_map, List.length_singleton] at hge
    omega
  have hD_mate : ∀ p ∈ D, padMate p ∈ D := fun p hp => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h; apply hp; have := congrArg μ.val h; rw [μ.property, padMate_padMate] at this; exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ padMate p ∈ Good := fun p hp => by
    by_contra h; push_neg at h; rcases h with ⟨hp1, hp2⟩
    have hgt1 : k < listRank pref (mkCPad p) (μ.val (mkCPad p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : k < listRank pref (mkCPad (padMate p)) (μ.val (mkCPad (padMate p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    apply hnomate p
    refine ⟨hmate_adj p, (Finset.mem_filter.mp hp).2, by rw [hmate_rank p]; omega, ?_⟩
    have hm : listRank pref (mkCPad (padMate p)) (mkCPad p) = 1 := by
      simpa [padMate_padMate] using hmate_rank (padMate p)
    rw [hm]; omega
  have hle1 : D.card ≤ 2 * Good.card := clean_card_pair_bound D Good padMate (fun p _ => padMate_padMate p) hcover
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, μ.val (mkCPad p) = mkCPad q := fun p hp => by
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : listRank pref (mkCPad p) (μ.val (mkCPad p)) ≤ k := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (mkCPad p) ≠ mkCPad (padMate p) := (Finset.mem_filter.mp hpD).2
    have hne_self : μ.val (mkCPad p) ≠ mkCPad p := fun heq => by rw [heq] at hple; have := hself_gt p; omega
    have hadj : μ.val (mkCPad p) ∈ pref (mkCPad p) := (hacc (mkCPad p)).resolve_left hne_self
    obtain ⟨q, hq_eq, hq_gt⟩ := cleanExt_pad_top_k he p (μ.val (mkCPad p)) hadj hne_mate hple
    change μ.val (mkCPad p) = mkCPad q at hq_eq
    change k < listRank pref (mkCPad q) (mkCPad p) at hq_gt
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm; have h1 : μ.val (mkCPad q) = mkCPad p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm; have hr := hmate_rank q; rw [← hqm] at hr; omega
    · intro hqG; have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (mkCPad q) = mkCPad p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q; omega
  let f : PadV k → CleanV φ k := fun p => μ.val (mkCPad p)
  have hsub_img : Good.image f ⊆ (D \ Good).image (mkCPad (φ := φ)) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hfeq⟩ := hgood_img p hp
    exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcard_good : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj (μ.val.injective heq))
  have hcard_sdiff : ((D \ Good).image (mkCPad (φ := φ))).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj heq)
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub_img; rw [hcard_good, hcard_sdiff] at this; exact this
  have hsdiff_card : (D \ Good).card + Good.card = D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image (mkCPad (φ := φ)) :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_good, hcard_sdiff]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, hqDG, hq⟩ := hgood_img p hpG
      exact ⟨q, fun h => (Finset.mem_sdiff.mp hqDG).2 (h ▸ hpG), hq⟩
    · have hmem : mkCPad (φ := φ) p ∈ (D \ Good).image (mkCPad (φ := φ)) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem; obtain ⟨q, hqG, hq⟩ := Finset.mem_image.mp hmem
      refine ⟨q, fun h => hpG (h ▸ hqG), ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, padMate_ne p, hpD⟩

/-- **Pad Containment on `CleanV`**: in any `k`-stable matching, every pad is matched to a distinct pad. -/
theorem clean_pad_containment {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)}
    (hμ : IsKStable (listGraph pref he.irrefl he.symm) (listRank pref) k μ) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkCPad p) = mkCPad q :=
  clean_pad_containment_of_no_mate_block hk he hμ.1 (fun p => hμ.2 (mkCPad p) (mkCPad (padMate p)))

private theorem not_mem_cP0 {φ : Formula} {k : ℕ} {z : CleanV φ k}
    (h : ∀ p : PadV k, z ≠ mkCPad p) : z ∉ cP0 φ k := by
  intro hm; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  obtain ⟨p, rfl⟩ := mem_padP0_isPad hv; exact h p rfl

private theorem not_mem_cP1 {φ : Formula} {k : ℕ} {z : CleanV φ k}
    (h : ∀ p : PadV k, z ≠ mkCPad p) : z ∉ cP1 φ k := by
  intro hm; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  obtain ⟨p, rfl⟩ := mem_padP1_isPad hv; exact h p rfl

private theorem cleanExt_rank_ge_of_prefix {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x z : CleanV φ k} {l₁ l₂ : List (CleanV φ k)}
    (hsplit : cleanBasePref φ hk x = l₁ ++ l₂)
    (hacc : z = x ∨ z ∈ pref x) (hnot : z ∉ l₁) :
    l₁.length + 1 ≤ listRank pref x z := by
  obtain ⟨tail, htail⟩ := he.extends_base x
  rcases hacc with rfl | hmem
  · rw [listRank_self, htail, hsplit, List.length_append, List.length_append]; omega
  · rw [listRank_of_mem pref he.irrefl hmem]
    change l₁.length + 1 ≤ posOf (pref x) z + 1
    rw [htail, hsplit, List.append_assoc]
    have := le_posOf_of_notMem_left (l₂ := l₂ ++ tail) hnot; omega

private theorem cleanExt_rank_of_split {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x y : CleanV φ k} {l₁ l₂ : List (CleanV φ k)}
    (hsplit : cleanBasePref φ hk x = l₁ ++ y :: l₂) (hnot : y ∉ l₁) :
    listRank pref x y = l₁.length + 1 := by
  have hm : y ∈ cleanBasePref φ hk x := by rw [hsplit]; simp
  rw [cleanExt_rank_of_mem_base he hm, hsplit, posOf_append_right hnot]
  simp [posOf]

theorem cleanExt_r0_r1 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 0) (mkCln 1) = 1 :=
  cleanExt_rank_of_split he (x := mkCln 0) (y := mkCln 1) (l₁ := [])
    (l₂ := mkCln 2 :: (cP0 φ k ++ mkCln 3 :: (cP1 φ k ++ (cReals φ k ++ cP2 φ k))))
    (by simp [cleanBasePref, List.append_assoc]) (by simp)

theorem cleanExt_r0_r2 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 0) (mkCln 2) = 2 :=
  cleanExt_rank_of_split he (x := mkCln 0) (y := mkCln 2) (l₁ := [mkCln 1])
    (l₂ := cP0 φ k ++ mkCln 3 :: (cP1 φ k ++ (cReals φ k ++ cP2 φ k)))
    (by simp [cleanBasePref, List.append_assoc]) (by simp [mkCln])

theorem cleanExt_r0_r3 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 0) (mkCln 3) = k + 2 := by
  have h := cleanExt_rank_of_split he (x := mkCln 0) (y := mkCln 3)
    (l₁ := [mkCln 1, mkCln 2] ++ cP0 φ k)
    (l₂ := cP1 φ k ++ cReals φ k ++ cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [not_mem_cP0 (z := mkCln 3) (fun p h => by cases h), mkCln])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
    padP0_length φ hk] at h; omega

theorem cleanExt_r2_r3 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 2) (mkCln 3) = 1 :=
  cleanExt_rank_of_split he (x := mkCln 2) (y := mkCln 3) (l₁ := [])
    (l₂ := cP0 φ k ++ mkCln 0 :: (cP1 φ k ++ mkCln 1 :: cP2 φ k))
    (by simp [cleanBasePref, List.append_assoc]) (by simp)

theorem cleanExt_r2_r0 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 2) (mkCln 0) = k + 1 := by
  have h := cleanExt_rank_of_split he (x := mkCln 2) (y := mkCln 0)
    (l₁ := [mkCln 3] ++ cP0 φ k)
    (l₂ := cP1 φ k ++ [mkCln 1] ++ cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [not_mem_cP0 (z := mkCln 0) (fun p h => by cases h), mkCln])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
    padP0_length φ hk] at h; omega

theorem cleanExt_r3_r0 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 3) (mkCln 0) = 1 :=
  cleanExt_rank_of_split he (x := mkCln 3) (y := mkCln 0) (l₁ := [])
    (l₂ := cP0 φ k ++ mkCln 2 :: (cP1 φ k ++ cP2 φ k))
    (by simp [cleanBasePref, List.append_assoc]) (by simp)

theorem cleanExt_r3_r2 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 3) (mkCln 2) = k + 1 := by
  have h := cleanExt_rank_of_split he (x := mkCln 3) (y := mkCln 2)
    (l₁ := [mkCln 0] ++ cP0 φ k)
    (l₂ := cP1 φ k ++ cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [not_mem_cP0 (z := mkCln 2) (fun p h => by cases h), mkCln])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
    padP0_length φ hk] at h; omega
/-- **Cleaner Containment on `CleanV`**: in any `k`-stable matching, every cleaner `rᵢ`
is matched to a cleaner `rⱼ`. -/
theorem clean_cleaner_containment {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)}
    (hμ : IsKStable (listGraph pref he.irrefl he.symm) (listRank pref) k μ) :
    ∀ i : Fin 4, ∃ j : Fin 4, μ.val (mkCln i) = mkCln j := by
  have hpad := clean_pad_containment hk he hμ
  have hnp : ∀ (i : Fin 4) (p : PadV k), μ.val (mkCln i) ≠ mkCPad p := fun i p heq => by
    obtain ⟨q, _, hq⟩ := hpad p
    have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1; cases h1
  have h3 : μ.val (mkCln 3) = mkCln 0 ∨ μ.val (mkCln 3) = mkCln 2 := by
    by_contra hnot; push_neg at hnot
    have hr3 : 2 * k + 1 ≤ listRank pref (mkCln 3) (μ.val (mkCln 3)) := by
      have hge := cleanExt_rank_ge_of_prefix he
        (l₁ := [mkCln 0] ++ cP0 φ k ++ [mkCln 2] ++ cP1 φ k) (l₂ := cP2 φ k)
        (by simp [cleanBasePref, List.append_assoc]) (hμ.1 (mkCln 3))
        (by simp [hnot.1, hnot.2, not_mem_cP0 (hnp 3), not_mem_cP1 (hnp 3)])
      simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1,
        List.length_map, padP0_length φ hk, padP1_length φ hk] at hge; omega
    have hne23 : μ.val (mkCln 2) ≠ mkCln 3 := fun heq =>
      hnot.2 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm)
    have hr2 : k + 1 ≤ listRank pref (mkCln 2) (μ.val (mkCln 2)) := by
      have hge := cleanExt_rank_ge_of_prefix he
        (l₁ := [mkCln 3] ++ cP0 φ k) (l₂ := [mkCln 0] ++ cP1 φ k ++ [mkCln 1] ++ cP2 φ k)
        (by simp [cleanBasePref, List.append_assoc]) (hμ.1 (mkCln 2))
        (by simp [hne23, not_mem_cP0 (hnp 2)])
      simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
        padP0_length φ hk] at hge; omega
    have hadj : (listGraph pref he.irrefl he.symm).Adj (mkCln 2) (mkCln 3) :=
      cleanExt_mem_of_mem_base he (by simp [cleanBasePref])
    exact hμ.2 (mkCln 2) (mkCln 3) ⟨hadj, hne23,
      by rw [cleanExt_r2_r3 he]; omega, by rw [cleanExt_r3_r2 he]; omega⟩
  have h0 : μ.val (mkCln 0) = mkCln 1 ∨ μ.val (mkCln 0) = mkCln 2 ∨ μ.val (mkCln 0) = mkCln 3 := by
    by_contra hnot; push_neg at hnot
    have hr0 : 2 * k + 2 ≤ listRank pref (mkCln 0) (μ.val (mkCln 0)) := by
      have hge := cleanExt_rank_ge_of_prefix he
        (l₁ := [mkCln 1, mkCln 2] ++ cP0 φ k ++ [mkCln 3] ++ cP1 φ k) (l₂ := cReals φ k ++ cP2 φ k)
        (by simp [cleanBasePref, List.append_assoc]) (hμ.1 (mkCln 0))
        (by simp [hnot.1, hnot.2.1, hnot.2.2, not_mem_cP0 (hnp 0), not_mem_cP1 (hnp 0)])
      simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1,
        List.length_map, padP0_length φ hk, padP1_length φ hk] at hge; omega
    have h32 : μ.val (mkCln 3) = mkCln 2 := h3.resolve_left fun h30 =>
      hnot.2.2 (by have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm)
    have hadj : (listGraph pref he.irrefl he.symm).Adj (mkCln 0) (mkCln 3) :=
      cleanExt_mem_of_mem_base he (by simp [cleanBasePref])
    exact hμ.2 (mkCln 0) (mkCln 3) ⟨hadj, hnot.2.2,
      by rw [cleanExt_r0_r3 he]; omega, by rw [h32, cleanExt_r3_r0 he, cleanExt_r3_r2 he]; omega⟩
  have h2 : μ.val (mkCln 2) = mkCln 3 ∨ μ.val (mkCln 2) = mkCln 0 ∨ μ.val (mkCln 2) = mkCln 1 := by
    by_contra hnot; push_neg at hnot
    have hr2 : 2 * k + 2 ≤ listRank pref (mkCln 2) (μ.val (mkCln 2)) := by
      have hge := cleanExt_rank_ge_of_prefix he
        (l₁ := [mkCln 3] ++ cP0 φ k ++ [mkCln 0] ++ cP1 φ k ++ [mkCln 1]) (l₂ := cP2 φ k)
        (by simp [cleanBasePref, List.append_assoc]) (hμ.1 (mkCln 2))
        (by simp [hnot.1, hnot.2.1, hnot.2.2, not_mem_cP0 (hnp 2), not_mem_cP1 (hnp 2)])
      simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1,
        List.length_map, padP0_length φ hk, padP1_length φ hk] at hge; omega
    have h30 : μ.val (mkCln 3) = mkCln 0 := h3.resolve_right fun h32 =>
      hnot.1 (by have := congrArg μ.val h32; rw [μ.property] at this; exact this.symm)
    have h03 : μ.val (mkCln 0) = mkCln 3 := by
      have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm
    have hadj : (listGraph pref he.irrefl he.symm).Adj (mkCln 0) (mkCln 2) :=
      cleanExt_mem_of_mem_base he (by simp [cleanBasePref])
    exact hμ.2 (mkCln 0) (mkCln 2) ⟨hadj, by rw [h03]; simp [mkCln],
      by rw [h03, cleanExt_r0_r2 he, cleanExt_r0_r3 he]; omega,
      by rw [cleanExt_r2_r0 he]; omega⟩
  have h1 : μ.val (mkCln 1) = mkCln 0 ∨ μ.val (mkCln 1) = mkCln 2 := by
    by_contra hnot; push_neg at hnot
    have h0ne1 : μ.val (mkCln 0) ≠ mkCln 1 := fun h =>
      hnot.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    have h2ne1 : μ.val (mkCln 2) ≠ mkCln 1 := fun h =>
      hnot.2 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    rcases h3 with h30 | h32
    · have h03 : μ.val (mkCln 0) = mkCln 3 := by
        have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm
      rcases h2 with h23 | h20 | h21
      · have := congrArg μ.val h23; rw [μ.property, h30] at this; simp [mkCln] at this
      · have := congrArg μ.val h20; rw [μ.property, h03] at this; simp [mkCln] at this
      · exact h2ne1 h21
    · have h23 : μ.val (mkCln 2) = mkCln 3 := by
        have := congrArg μ.val h32; rw [μ.property] at this; exact this.symm
      rcases h0 with h01 | h02 | h03
      · exact h0ne1 h01
      · have := congrArg μ.val h02; rw [μ.property, h23] at this; simp [mkCln] at this
      · have := congrArg μ.val h03; rw [μ.property, h32] at this; simp [mkCln] at this
  intro i; fin_cases i
  · rcases h0 with h | h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rcases h1 with h | h
    · exact ⟨0, h⟩
    · exact ⟨2, h⟩
  · rcases h2 with h | h | h
    · exact ⟨3, h⟩
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rcases h3 with h | h
    · exact ⟨0, h⟩
    · exact ⟨2, h⟩

private theorem not_mem_cPb_of_real {φ : Formula} {k : ℕ} {r : VarV φ ⊕ ClauseV φ} :
    mkCReal r ∉ cPb φ k := by
  intro hm; obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
  have hv2 : v ∈ padP2 φ k := List.mem_of_mem_take hv
  obtain ⟨p, rfl⟩ := mem_padP2_isPad hv2; cases heq

private theorem not_mem_cP2'_of_real {φ : Formula} {k : ℕ} {r : VarV φ ⊕ ClauseV φ} :
    mkCReal r ∉ cP2' φ k := by
  intro hm; obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
  have hv2 : v ∈ padP2 φ k := List.mem_of_mem_drop hv
  obtain ⟨p, rfl⟩ := mem_padP2_isPad hv2; cases heq

private theorem posOf_lt_length_of_mem {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : posOf l a < l.length :=
  List.idxOf_lt_length_iff.mpr h

theorem cleanExt_real_core_rank {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r s : VarV φ ⊕ ClauseV φ) (hmem : (Sum.inr s : V φ k) ∈ realCorePref φ k r) :
    listRank pref (mkCReal r) (mkCReal s) =
      (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k := by
  have hm1 : mkCReal s ∈ cleanBasePref φ hk (mkCReal r) := by
    simp only [cleanBasePref, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨Sum.inr s, hmem, rfl⟩))
  have hbp : basePref φ hk (Sum.inr r) = realCorePref φ k r ++ padP2 φ k :=
    basePref_real_eq φ hk r
  have hm2 : (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r) := by
    rw [hbp]; exact List.mem_append_left _ hmem
  have hr2 : (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) =
      posOf (realCorePref φ k r) (Sum.inr s) + 1 := by
    simp only [profileInc, listProfile_rank]
    rw [listRank_of_mem _ (not_mem_basePref_self φ hk) hm2]
    change posOf (basePref φ hk (Sum.inr r)) (Sum.inr s) + 1 = _
    rw [hbp, posOf_append_left hmem]
  rw [hr2, cleanExt_rank_of_mem_base he hm1]
  have hcb : cleanBasePref φ hk (mkCReal r) =
      ([mkCln 0] ++ cPb φ k) ++ ((realCorePref φ k r).map mkCV ++ ([mkCln 1] ++ cP2' φ k)) := by
    simp [cleanBasePref, List.append_assoc]
  have hnot : mkCReal s ∉ [mkCln 0] ++ cPb φ k := by
    simp [mkCln, mkCReal, not_mem_cPb_of_real]
  rw [hcb, posOf_append_right hnot,
    posOf_append_left (List.mem_map.mpr ⟨Sum.inr s, hmem, rfl⟩),
    posOf_map_inj (f := @mkCV φ k) Sum.inr_injective]
  simp only [List.length_append, List.length_singleton, cPb, List.length_map, padPb_length φ hk]
  omega

theorem cleanExt_real_noncore_rank_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r s : VarV φ ⊕ ClauseV φ)
    (hacc : mkCReal (k := k) s = mkCReal (k := k) r ∨ mkCReal (k := k) s ∈ pref (mkCReal r))
    (hnot : (Sum.inr s : V φ k) ∉ realCorePref φ k r) :
    (realCorePref φ k r).length + 2 * k + 3 ≤ listRank pref (mkCReal r) (mkCReal s) := by
  have hnot_cb : mkCReal (k := k) s ∉ cleanBasePref φ hk (mkCReal r) := by
    simp only [cleanBasePref, mkCReal, List.mem_append, List.mem_singleton, List.mem_map]
    rintro ((((h | h) | ⟨z, hz, heq⟩) | h) | h)
    · cases h
    · exact not_mem_cPb_of_real h
    · exact hnot (Sum.inr.inj heq ▸ hz)
    · cases h
    · exact not_mem_cP2'_of_real h
  have hge := cleanExt_rank_ge_of_not_mem_base he hacc hnot_cb
  have hlen : (cleanBasePref φ hk (mkCReal r)).length = (realCorePref φ k r).length + 2 * k + 2 := by
    simp only [cleanBasePref, List.length_append, List.length_singleton, cPb, cP2',
      List.length_map, padPb_length φ hk, padP2'_length φ hk]
    omega
  omega

/-- Restrict a matching on `CleanV φ k` that preserves `mkCV` to a matching on `V φ k`. -/
def restrictCleanMatching {φ : Formula} {k : ℕ} (μ : Matching (CleanV φ k))
    (hinv : ∀ x : V φ k, ∃ y : V φ k, μ.val (mkCV x) = mkCV y) : Matching (V φ k) :=
  let f : V φ k → V φ k := fun x => match μ.val (mkCV x) with | Sum.inr y => y | Sum.inl _ => x
  have hf : Function.Involutive f := fun x => by
    obtain ⟨y, hy⟩ := hinv x
    have hy' : μ.val (mkCV y) = mkCV x := by rw [← hy, μ.property]
    simp [f, mkCV, hy, hy']
  ⟨⟨f, f, hf, hf⟩, hf⟩

theorem restrictCleanMatching_spec {φ : Formula} {k : ℕ} {μ : Matching (CleanV φ k)}
    (hinv : ∀ x : V φ k, ∃ y : V φ k, μ.val (mkCV x) = mkCV y) (x : V φ k) :
    mkCV ((restrictCleanMatching μ hinv).val x) = μ.val (mkCV x) := by
  obtain ⟨y, hy⟩ := hinv x; simp [restrictCleanMatching, mkCV, hy]

/-- Soundness for incomplete lists (`cleanProfileInc`): any `k`-stable matching implies `φ.Satisfiable`. -/
theorem cleanInc_isKStable_sound {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CleanV φ k)}
    (hμ : IsKStable (cleanGraphInc φ hk) (cleanProfileInc φ hk).rank k μ) :
    φ.Satisfiable := by
  have he := cleanExt_base φ hk
  have hμ' : IsKStable (listGraph (cleanBasePref φ hk) he.irrefl he.symm)
      (listRank (cleanBasePref φ hk)) k μ := hμ
  have hpad := clean_pad_containment hk he hμ'
  have hcln := clean_cleaner_containment hk he hμ'
  have hinv : ∀ x : V φ k, ∃ y : V φ k, μ.val (mkCV x) = mkCV y := fun x => by
    cases hx : μ.val (mkCV x) with
    | inl i =>
      obtain ⟨j, hj⟩ := hcln i
      have := congrArg μ.val hx; rw [μ.property, hj] at this; cases this
    | inr y => exact ⟨y, rfl⟩
  let μV := restrictCleanMatching μ hinv
  have hreal_mem : ∀ (r : VarV φ ⊕ ClauseV φ) (s : VarV φ ⊕ ClauseV φ),
      (graphInc φ hk).Adj (Sum.inr r) (Sum.inr s) → (Sum.inr s : V φ k) ∈ realCorePref φ k r := by
    intro r s hadj
    change (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r) at hadj
    rw [basePref_real_eq φ hk r, List.mem_append] at hadj
    exact hadj.resolve_right fun h => by obtain ⟨p, hp⟩ := mem_padP2_isPad h; cases hp
  have hμV_acc : IsAcceptable (graphInc φ hk) μV := fun x => by
    rcases hμ'.1 (mkCV x) with hfix | hadj
    · left; exact Sum.inr.inj ((restrictCleanMatching_spec hinv x).trans hfix)
    · right
      rw [← restrictCleanMatching_spec hinv x] at hadj
      change mkCV (μV.val x) ∈ cleanBasePref φ hk (mkCV x) at hadj
      rw [mem_cleanBasePref_v_iff] at hadj
      cases x with
      | inl p =>
        rcases hadj with hc | ⟨z, hz, heq⟩
        · simp [mkCln, mkCV] at hc
        · exact Sum.inr.inj heq ▸ hz
      | inr r =>
        rcases hadj with hc | ⟨z, hz, heq⟩
        · simp [mkCln, mkCV] at hc
        · exact Sum.inr.inj heq ▸ hz
  have hμV_stab : IsKStable (graphInc φ hk) (profileInc φ hk).rank k μV := by
    refine ⟨hμV_acc, fun x y ⟨hadj, hne, hgx, hgy⟩ => ?_⟩
    have hadjC : (listGraph (cleanBasePref φ hk) he.irrefl he.symm).Adj (mkCV x) (mkCV y) := by
      change mkCV y ∈ cleanBasePref φ hk (mkCV x)
      rw [mem_cleanBasePref_v_iff]
      cases x <;> exact Or.inr ⟨y, hadj, rfl⟩
    have hneC : μ.val (mkCV x) ≠ mkCV y := by
      rw [← restrictCleanMatching_spec hinv x]; exact fun h => hne (Sum.inr.inj h)
    have hpad_no_real : ∀ (p : PadV k) (r : VarV φ ⊕ ClauseV φ),
        ¬((profileInc φ hk).rank (mkPad p) (Sum.inr r) + k ≤
          (profileInc φ hk).rank (mkPad p) (μV.val (mkPad p))) := fun p r hle => by
      obtain ⟨q, hqne, hq⟩ := hpad p
      have hμp : μV.val (mkPad p) = mkPad q := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hq)
      rw [hμp] at hle
      have hqmem : mkPad q ∈ padOnlyPref φ hk p := mem_padOnlyPref_of_ne φ hk hqne
      have hrq : (profileInc φ hk).rank (mkPad p) (mkPad q) ≤ (padOnlyPref φ hk p).length := by
        simp only [profileInc, listProfile_rank]
        rw [listRank_of_mem _ (not_mem_basePref_self φ hk) (List.mem_append_left _ hqmem)]
        change posOf (padOnlyPref φ hk p ++ allReals φ k) (mkPad q) + 1 ≤ _
        rw [posOf_append_left hqmem]
        have := posOf_lt_length_of_mem hqmem; omega
      have hrr : (padOnlyPref φ hk p).length + 1 ≤ (profileInc φ hk).rank (mkPad p) (Sum.inr r) := by
        have hrm : (Sum.inr r : V φ k) ∈ basePref φ hk (mkPad p) :=
          List.mem_append_right _ ((mem_allReals_iff φ k _).mpr (fun _ h => by cases h))
        simp only [profileInc, listProfile_rank]
        rw [listRank_of_mem _ (not_mem_basePref_self φ hk) hrm]
        change _ ≤ posOf (padOnlyPref φ hk p ++ allReals φ k) (Sum.inr r) + 1
        have hnot : (Sum.inr r : V φ k) ∉ padOnlyPref φ hk p := fun h => by
          obtain ⟨q', _, h'⟩ := padOnlyPref_mem_isPad φ hk h; cases h'
        have := le_posOf_of_notMem_left (l₂ := allReals φ k) hnot; omega
      omega
    have hreal_gain : ∀ (r s : VarV φ ⊕ ClauseV φ),
        (graphInc φ hk).Adj (Sum.inr r) (Sum.inr s) →
        (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k ≤
          (profileInc φ hk).rank (Sum.inr r) (μV.val (Sum.inr r)) →
        listRank (cleanBasePref φ hk) (mkCReal r) (mkCReal s) + k ≤
          listRank (cleanBasePref φ hk) (mkCReal r) (μ.val (mkCReal r)) := fun r s hadj' hle => by
      have hsc : (Sum.inr s : V φ k) ∈ realCorePref φ k r := hreal_mem r s hadj'
      rw [← restrictCleanMatching_spec hinv (Sum.inr r)]
      cases hμr : μV.val (Sum.inr r) with
      | inl p =>
        obtain ⟨q, _, hq⟩ := hpad p
        have h1 : μ.val (mkCReal r) = mkCPad p := by
          rw [← restrictCleanMatching_spec hinv (Sum.inr r), hμr]
        have h2 := congrArg μ.val h1; rw [μ.property, hq] at h2; cases h2
      | inr t =>
        rw [hμr] at hle
        change listRank (cleanBasePref φ hk) (mkCReal r) (mkCReal s) + k ≤
          listRank (cleanBasePref φ hk) (mkCReal r) (mkCReal t)
        rw [cleanExt_real_core_rank he r s hsc]
        by_cases htc : (Sum.inr t : V φ k) ∈ realCorePref φ k r
        · rw [cleanExt_real_core_rank he r t htc]; omega
        · have hacc_t : mkCReal (k := k) t = mkCReal (k := k) r ∨
              mkCReal (k := k) t ∈ cleanBasePref φ hk (mkCReal r) := by
            have := hμ'.1 (mkCReal r)
            rw [← restrictCleanMatching_spec hinv (Sum.inr r), hμr] at this
            exact this
          have hge := cleanExt_real_noncore_rank_ge he r t hacc_t htc
          have hrs : (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) ≤ (realCorePref φ k r).length := by
            simp only [profileInc, listProfile_rank]
            rw [listRank_of_mem _ (not_mem_basePref_self φ hk) (by rw [basePref_real_eq]; exact List.mem_append_left _ hsc)]
            change posOf (basePref φ hk (Sum.inr r)) (Sum.inr s) + 1 ≤ _
            rw [basePref_real_eq, posOf_append_left hsc]
            have := posOf_lt_length_of_mem hsc; omega
          omega
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        obtain ⟨p', hp'ne, hp'⟩ := hpad p
        obtain ⟨q', hq'ne, hq'⟩ := hpad q
        have hμp : μV.val (mkPad p) = mkPad p' := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hp')
        have hμq : μV.val (mkPad q) = mkPad q' := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hq')
        have hpq : q ≠ p := fun h => hadj.ne (congrArg mkPad h.symm)
        exact hμ'.2 (mkCPad p) (mkCPad q) ⟨hadjC, hneC,
          by rw [hp', cleanExt_pad_rank_eq he hpq, cleanExt_pad_rank_eq he hp'ne, ← hμp]; exact hgx,
          by rw [hq', cleanExt_pad_rank_eq he hpq.symm, cleanExt_pad_rank_eq he hq'ne, ← hμq]; exact hgy⟩
      | inr s => exact hpad_no_real p s hgx
    | inr r =>
      cases y with
      | inl q => exact hpad_no_real q r hgy
      | inr s =>
        exact hμ'.2 (mkCReal r) (mkCReal s) ⟨hadjC, hneC,
          hreal_gain r s hadj hgx, hreal_gain s r hadj.symm hgy⟩
  exact validRank_sound hk (validRank_profileInc φ hk) hμV_stab

private theorem cleanComp_real_tail_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (r : VarV φ ⊕ ClauseV φ) :
    (allCleanV φ k).filter (fun z => decide (z ≠ mkCReal r) && !memB z (cleanBasePref φ hk (mkCReal r))) =
      [mkCln 2, mkCln 3] ++
        ((allV φ k).filter (fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r)))).map mkCV := by
  have hcln_mem : ∀ i : Fin 4, mkCln (φ := φ) (k := k) i ∈ cleanBasePref φ hk (mkCReal r) ↔
      i = 0 ∨ i = 1 := by
    intro i; rw [mem_cleanBasePref_v_iff]
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, mkCln, mkCV,
      Sum.inl.injEq, reduceCtorEq]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨_, _, h⟩)
      · exact ha
      · cases h
    · exact fun h => Or.inl ⟨i, h, rfl⟩
  have hmem_v : ∀ v : V φ k,
      mkCV v ∈ cleanBasePref φ hk (mkCReal r) ↔ v ∈ basePref φ hk (Sum.inr r) := by
    intro v; rw [mem_cleanBasePref_v_iff]
    constructor
    · rintro (h | ⟨z, hz, heq⟩)
      · simp [mkCln, mkCV] at h
      · exact Sum.inr.inj heq ▸ hz
    · exact fun hv => Or.inr ⟨v, hv, rfl⟩
  unfold allCleanV
  rw [List.filter_append]
  congr 1
  · have h0 : (!memB (mkCln (φ := φ) (k := k) 0) (cleanBasePref φ hk (mkCReal r))) = false := by
      cases h : (!memB (mkCln (φ := φ) (k := k) 0) (cleanBasePref φ hk (mkCReal r)))
      · rfl
      · exfalso; exact not_memB_iff.mp h ((hcln_mem 0).mpr (Or.inl rfl))
    have h1 : (!memB (mkCln (φ := φ) (k := k) 1) (cleanBasePref φ hk (mkCReal r))) = false := by
      cases h : (!memB (mkCln (φ := φ) (k := k) 1) (cleanBasePref φ hk (mkCReal r)))
      · rfl
      · exfalso; exact not_memB_iff.mp h ((hcln_mem 1).mpr (Or.inr rfl))
    have h2 : (!memB (mkCln (φ := φ) (k := k) 2) (cleanBasePref φ hk (mkCReal r))) = true :=
      not_memB_iff.mpr (by rw [hcln_mem]; decide)
    have h3 : (!memB (mkCln (φ := φ) (k := k) 3) (cleanBasePref φ hk (mkCReal r))) = true :=
      not_memB_iff.mpr (by rw [hcln_mem]; decide)
    simp [allCln, h0, h1, h2, h3, mkCln, mkCReal]
  · rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro v _
    simp only [Function.comp_apply, mkCV, mkCReal, ne_eq, Sum.inr.injEq]
    congr 1
    by_cases hv : v ∈ basePref φ hk (Sum.inr r)
    · have h1 : (!memB (Sum.inr v : CleanV φ k) (cleanBasePref φ hk (Sum.inr (Sum.inr r)))) = false := by
        cases h : (!memB (Sum.inr v : CleanV φ k) (cleanBasePref φ hk (Sum.inr (Sum.inr r))))
        · rfl
        · exfalso; exact not_memB_iff.mp h ((hmem_v v).mpr hv)
      have h2 : (!memB v (basePref φ hk (Sum.inr r))) = false := by
        cases h : (!memB v (basePref φ hk (Sum.inr r)))
        · rfl
        · exfalso; exact not_memB_iff.mp h hv
      rw [h1, h2]
    · rw [not_memB_iff.mpr (fun h => hv ((hmem_v v).mp h)), not_memB_iff.mpr hv]

theorem cleanComp_real_noncore_rank (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (r s : VarV φ ⊕ ClauseV φ) (hnot : (Sum.inr s : V φ k) ∉ realCorePref φ k r) :
    (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal s) =
      (profileComp φ hk).rank (Sum.inr r) (Sum.inr s) + 4 := by
  have hnot_bp : (Sum.inr s : V φ k) ∉ basePref φ hk (Sum.inr r) := by
    rw [basePref_real_eq φ hk r, List.mem_append]
    rintro (h | h)
    · exact hnot h
    · obtain ⟨p, hp⟩ := mem_padP2_isPad h; cases hp
  have hnot_cb : mkCReal (k := k) s ∉ cleanBasePref φ hk (mkCReal r) := by
    rw [mem_cleanBasePref_v_iff]
    rintro (h | ⟨z, hz, heq⟩)
    · simp [mkCln, mkCReal] at h
    · exact hnot_bp (Sum.inr.inj heq ▸ hz)
  have hlen_cb : (cleanBasePref φ hk (mkCReal r)).length = (basePref φ hk (Sum.inr r)).length + 2 := by
    rw [basePref_real_eq φ hk r]
    simp only [cleanBasePref, List.length_append, List.length_singleton, cPb, cP2',
      List.length_map, padPb_length φ hk, padP2'_length φ hk, padP2_length φ hk]
    omega
  simp only [cleanProfileComp, profileComp, completeListProfile_rank]
  by_cases hsr : s = r
  · rw [hsr, listRank_self, listRank_self]
    unfold cleanPrefComp prefComp
    rw [cleanComp_real_tail_eq φ hk r]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    have hfilt_eq :
        ((allV φ k).filter fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r))) =
        ((allV φ k).filter fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r))) := by
      apply List.filter_congr; intro z _; congr 1
    rw [hfilt_eq]; omega
  · have hm1 : mkCReal (k := k) s ∈ cleanPrefComp φ hk (mkCReal r) :=
      mem_cleanPrefComp_of_ne φ hk _ _ (fun h => hsr (Sum.inr.inj (Sum.inr.inj h)))
    have hm2 : (Sum.inr s : V φ k) ∈ prefComp φ hk (Sum.inr r) :=
      (mem_prefComp_iff φ hk _ _).mpr (fun h => hsr (Sum.inr.inj h))
    rw [listRank_of_mem _ (not_mem_cleanPrefComp_self φ hk) hm1,
      listRank_of_mem _ (not_mem_prefComp_self φ hk) hm2]
    change posOf (cleanPrefComp φ hk (mkCReal r)) (mkCReal s) + 1 =
      posOf (prefComp φ hk (Sum.inr r)) (Sum.inr s) + 1 + 4
    unfold cleanPrefComp prefComp
    rw [cleanComp_real_tail_eq φ hk r, posOf_append_right hnot_cb, posOf_append_right hnot_bp,
      posOf_append_right (by simp [mkCln, mkCReal]),
      posOf_map_inj (f := @mkCV φ k) Sum.inr_injective]
    simp only [List.length_cons, List.length_nil]
    have hfilt_eq :
        ((allV φ k).filter fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r))) =
        ((allV φ k).filter fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r))) := by
      apply List.filter_congr; intro z _; congr 1
    rw [hfilt_eq]; omega
/-- Soundness for complete graphs (`cleanProfileComp`): any `k`-stable matching implies `φ.Satisfiable`. -/
theorem cleanComp_isKStable_sound {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CleanV φ k)}
    (hμ : IsKStable (⊤ : SimpleGraph (CleanV φ k)) (cleanProfileComp φ hk).rank k μ) :
    φ.Satisfiable := by
  have he := cleanExt_comp φ hk
  have hG : listGraph (cleanPrefComp φ hk) he.irrefl he.symm = ⊤ := by
    ext x y; simp only [listGraph, SimpleGraph.top_adj]
    exact ⟨fun h heq => he.irrefl x (heq ▸ h), fun h => mem_cleanPrefComp_of_ne φ hk x y (Ne.symm h)⟩
  have hμ' : IsKStable (listGraph (cleanPrefComp φ hk) he.irrefl he.symm)
      (listRank (cleanPrefComp φ hk)) k μ := by rw [hG]; exact hμ
  have hpad := clean_pad_containment hk he hμ'
  have hcln := clean_cleaner_containment hk he hμ'
  have hinv : ∀ x : V φ k, ∃ y : V φ k, μ.val (mkCV x) = mkCV y := fun x => by
    cases hx : μ.val (mkCV x) with
    | inl i =>
      obtain ⟨j, hj⟩ := hcln i
      have := congrArg μ.val hx; rw [μ.property, hj] at this; cases this
    | inr y => exact ⟨y, rfl⟩
  let μV := restrictCleanMatching μ hinv
  have hcomp_eq_inc : ∀ (x y : V φ k), y ∈ basePref φ hk x →
      (profileComp φ hk).rank x y = (profileInc φ hk).rank x y := fun x y hy => by
    simp only [profileComp, profileInc, completeListProfile_rank, listProfile_rank]
    rw [listRank_of_mem _ (not_mem_prefComp_self φ hk) (List.mem_append_left _ hy),
      listRank_of_mem _ (not_mem_basePref_self φ hk) hy]
    change posOf (prefComp φ hk x) y + 1 = posOf (basePref φ hk x) y + 1
    unfold prefComp; rw [posOf_append_left hy]
  have hμV_stab : IsKStable (⊤ : SimpleGraph (V φ k)) (profileComp φ hk).rank k μV := by
    refine ⟨fun x => by by_cases h : μV.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h),
      fun x y ⟨hadj, hne, hgx, hgy⟩ => ?_⟩
    have hadjC : (⊤ : SimpleGraph (CleanV φ k)).Adj (mkCV x) (mkCV y) :=
      fun h => hadj (Sum.inr.inj h)
    have hneC : μ.val (mkCV x) ≠ mkCV y := by
      rw [← restrictCleanMatching_spec hinv x]; exact fun h => hne (Sum.inr.inj h)
    have hpad_no_real : ∀ (p : PadV k) (r : VarV φ ⊕ ClauseV φ),
        ¬((profileComp φ hk).rank (mkPad p) (Sum.inr r) + k ≤
          (profileComp φ hk).rank (mkPad p) (μV.val (mkPad p))) := fun p r hle => by
      obtain ⟨q, hqne, hq⟩ := hpad p
      have hμp : μV.val (mkPad p) = mkPad q := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hq)
      rw [hμp] at hle
      have hqmem : mkPad q ∈ padOnlyPref φ hk p := mem_padOnlyPref_of_ne φ hk hqne
      have hrm : (Sum.inr r : V φ k) ∈ basePref φ hk (mkPad p) :=
        List.mem_append_right _ ((mem_allReals_iff φ k _).mpr (fun _ h => by cases h))
      rw [hcomp_eq_inc _ _ hrm, hcomp_eq_inc _ _ (List.mem_append_left _ hqmem)] at hle
      simp only [profileInc, listProfile_rank] at hle
      rw [listRank_of_mem _ (not_mem_basePref_self φ hk) hrm,
        listRank_of_mem _ (not_mem_basePref_self φ hk) (List.mem_append_left _ hqmem)] at hle
      change posOf (padOnlyPref φ hk p ++ allReals φ k) (Sum.inr r) + 1 + k ≤
        posOf (padOnlyPref φ hk p ++ allReals φ k) (mkPad q) + 1 at hle
      rw [posOf_append_left hqmem] at hle
      have h1 := posOf_lt_length_of_mem hqmem
      have hnot : (Sum.inr r : V φ k) ∉ padOnlyPref φ hk p := fun h => by
        obtain ⟨q', _, h'⟩ := padOnlyPref_mem_isPad φ hk h; cases h'
      have h2 := le_posOf_of_notMem_left (l₂ := allReals φ k) hnot; omega
    have hreal_gain : ∀ (r s : VarV φ ⊕ ClauseV φ),
        (profileComp φ hk).rank (Sum.inr r) (Sum.inr s) + k ≤
          (profileComp φ hk).rank (Sum.inr r) (μV.val (Sum.inr r)) →
        (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal s) + k ≤
          (cleanProfileComp φ hk).rank (mkCReal r) (μ.val (mkCReal r)) := fun r s hle => by
      rw [← restrictCleanMatching_spec hinv (Sum.inr r)]
      cases hμr : μV.val (Sum.inr r) with
      | inl p =>
        obtain ⟨q, _, hq⟩ := hpad p
        have h1 : μ.val (mkCReal r) = mkCPad p := by
          rw [← restrictCleanMatching_spec hinv (Sum.inr r), hμr]
        have h2 := congrArg μ.val h1; rw [μ.property, hq] at h2; cases h2
      | inr t =>
        rw [hμr] at hle
        change (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal s) + k ≤
          (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal t)
        by_cases hsc : (Sum.inr s : V φ k) ∈ realCorePref φ k r
        · have hs_bp : (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r) := by
            rw [basePref_real_eq]; exact List.mem_append_left _ hsc
          rw [hcomp_eq_inc _ _ hs_bp] at hle
          have hs_clean : (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal s) =
              (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k :=
            cleanExt_real_core_rank he r s hsc
          by_cases htc : (Sum.inr t : V φ k) ∈ realCorePref φ k r
          · have ht_bp : (Sum.inr t : V φ k) ∈ basePref φ hk (Sum.inr r) := by
              rw [basePref_real_eq]; exact List.mem_append_left _ htc
            rw [hcomp_eq_inc _ _ ht_bp] at hle
            have ht_clean : (cleanProfileComp φ hk).rank (mkCReal r) (mkCReal t) =
                (profileInc φ hk).rank (Sum.inr r) (Sum.inr t) + k :=
              cleanExt_real_core_rank he r t htc
            omega
          · have ht_ge := cleanExt_real_noncore_rank_ge he r t
              (by by_cases h : t = r; exact Or.inl (by rw [h]); exact Or.inr (mem_cleanPrefComp_of_ne φ hk _ _ (fun heq => h (Sum.inr.inj (Sum.inr.inj heq))))) htc
            have hrs : (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) ≤ (realCorePref φ k r).length := by
              simp only [profileInc, listProfile_rank]
              rw [listRank_of_mem _ (not_mem_basePref_self φ hk) hs_bp]
              change posOf (basePref φ hk (Sum.inr r)) (Sum.inr s) + 1 ≤ _
              rw [basePref_real_eq, posOf_append_left hsc]
              have := posOf_lt_length_of_mem hsc; omega
            change listRank (cleanPrefComp φ hk) (mkCReal r) (mkCReal s) + k ≤
              listRank (cleanPrefComp φ hk) (mkCReal r) (mkCReal t)
            change listRank (cleanPrefComp φ hk) (mkCReal r) (mkCReal s) = _ at hs_clean
            omega
        · by_cases htc : (Sum.inr t : V φ k) ∈ realCorePref φ k r
          · exfalso
            have ht_bp : (Sum.inr t : V φ k) ∈ basePref φ hk (Sum.inr r) := by
              rw [basePref_real_eq]; exact List.mem_append_left _ htc
            rw [hcomp_eq_inc _ _ ht_bp] at hle
            have hrt : (profileInc φ hk).rank (Sum.inr r) (Sum.inr t) ≤ (realCorePref φ k r).length := by
              simp only [profileInc, listProfile_rank]
              rw [listRank_of_mem _ (not_mem_basePref_self φ hk) ht_bp]
              change posOf (basePref φ hk (Sum.inr r)) (Sum.inr t) + 1 ≤ _
              rw [basePref_real_eq, posOf_append_left htc]
              have := posOf_lt_length_of_mem htc; omega
            have hnot_bp : (Sum.inr s : V φ k) ∉ basePref φ hk (Sum.inr r) := by
              rw [basePref_real_eq, List.mem_append]; rintro (h | h)
              · exact hsc h
              · obtain ⟨p, hp⟩ := mem_padP2_isPad h; cases hp
            have hrs_ge : (realCorePref φ k r).length + 1 ≤ (profileComp φ hk).rank (Sum.inr r) (Sum.inr s) := by
              simp only [profileComp, completeListProfile_rank]
              by_cases hsr : s = r
              · subst hsr; rw [listRank_self]; unfold prefComp; rw [List.length_append, basePref_real_eq, List.length_append]; omega
              · rw [listRank_of_mem _ (not_mem_prefComp_self φ hk) ((mem_prefComp_iff φ hk _ _).mpr (fun h => hsr (Sum.inr.inj h)))]
                change _ ≤ posOf (prefComp φ hk (Sum.inr r)) (Sum.inr s) + 1
                unfold prefComp
                have hlen : (basePref φ hk (Sum.inr r)).length = (realCorePref φ k r).length + (padP2 φ k).length := by
                  rw [basePref_real_eq, List.length_append]
                have h1 := le_posOf_of_notMem_left (l₂ := (allV φ k).filter fun z => decide (z ≠ Sum.inr r) && !memB z (basePref φ hk (Sum.inr r))) hnot_bp
                refine Nat.le_trans ?_ (Nat.add_le_add_right (le_posOf_of_notMem_left hnot_bp) 1)
                omega
            omega
          · rw [cleanComp_real_noncore_rank φ hk r s hsc, cleanComp_real_noncore_rank φ hk r t htc]
            omega
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        obtain ⟨p', hp'ne, hp'⟩ := hpad p
        obtain ⟨q', hq'ne, hq'⟩ := hpad q
        have hμp : μV.val (mkPad p) = mkPad p' := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hp')
        have hμq : μV.val (mkPad q) = mkPad q' := Sum.inr.inj ((restrictCleanMatching_spec hinv _).trans hq')
        have hpq : q ≠ p := fun h => hadj (congrArg mkPad h.symm)
        have h1 : (profileComp φ hk).rank (mkPad p) (mkPad q) = (profileInc φ hk).rank (mkPad p) (mkPad q) :=
          hcomp_eq_inc _ _ (List.mem_append_left _ (mem_padOnlyPref_of_ne φ hk hpq))
        have h2 : (profileComp φ hk).rank (mkPad p) (mkPad p') = (profileInc φ hk).rank (mkPad p) (mkPad p') :=
          hcomp_eq_inc _ _ (List.mem_append_left _ (mem_padOnlyPref_of_ne φ hk hp'ne))
        have h3 : (profileComp φ hk).rank (mkPad q) (mkPad p) = (profileInc φ hk).rank (mkPad q) (mkPad p) :=
          hcomp_eq_inc _ _ (List.mem_append_left _ (mem_padOnlyPref_of_ne φ hk hpq.symm))
        have h4 : (profileComp φ hk).rank (mkPad q) (mkPad q') = (profileInc φ hk).rank (mkPad q) (mkPad q') :=
          hcomp_eq_inc _ _ (List.mem_append_left _ (mem_padOnlyPref_of_ne φ hk hq'ne))
        exact hμ.2 (mkCPad p) (mkCPad q) ⟨hadjC, hneC,
          by change listRank (cleanPrefComp φ hk) _ _ + k ≤ listRank (cleanPrefComp φ hk) _ _
             rw [hp', cleanExt_pad_rank_eq he hpq, cleanExt_pad_rank_eq he hp'ne, ← h1, ← h2, ← hμp]; exact hgx,
          by change listRank (cleanPrefComp φ hk) _ _ + k ≤ listRank (cleanPrefComp φ hk) _ _
             rw [hq', cleanExt_pad_rank_eq he hpq.symm, cleanExt_pad_rank_eq he hq'ne, ← h3, ← h4, ← hμq]; exact hgy⟩
      | inr s => exact hpad_no_real p s hgx
    | inr r =>
      cases y with
      | inl q => exact hpad_no_real q r hgy
      | inr s => exact hμ.2 (mkCReal r) (mkCReal s) ⟨hadjC, hneC, hreal_gain r s hgx, hreal_gain s r hgy⟩
  exact validRank_sound hk (validRank_profileComp φ hk) hμV_stab

end CleanSoundness

/-! ## Section 4: 4-Stage Constructive Convergence -/

section CleanCompleteness

open Roommates.Complexity

private theorem blockingMove_apply_old_left {α : Type*} [DecidableEq α]
    (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hni : μ.val i ≠ i) :
    (blockingMove μ hij hneq).val (μ.val i) = μ.val i := by
  simp [blockingMove, blockingMoveFun, hni, hneq]

private theorem kStep_of_bp {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable G μ) {i j : α} (hbp : IsKBlockingPair G rank k μ i j) :
    KBlockingStep G rank k μ (blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1) :=
  ⟨hacc, i, j, hbp, rfl⟩

private theorem cleanExt_pad_mate_adj {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) (p : PadV k) :
    (listGraph pref he.irrefl he.symm).Adj (mkCPad p) (mkCPad (padMate p)) :=
  cleanExt_mem_of_mem_base he (by simp [cleanBasePref, padOnlyPref])

private theorem cleanExt_pad_mate_rank {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) (p : PadV k) :
    listRank pref (mkCPad p) (mkCPad (padMate p)) = 1 := by
  rw [cleanExt_pad_rank_eq he (padMate_ne p)]; exact (validRank_profileInc φ hk).pad_mate_rank p

private theorem cleanExt_rank_pos {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {x y : CleanV φ k} (h : (listGraph pref he.irrefl he.symm).Adj x y) :
    1 ≤ listRank pref x y := by
  rw [listRank_of_mem pref he.irrefl h]; omega

private theorem kStep_preserves_pad_mate {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} {i j : CleanV φ k}
    (hbp : IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ i j)
    {r : PadV k} (hr : μ.val (mkCPad r) = mkCPad (padMate r)) :
    (blockingMove μ ((listGraph pref he.irrefl he.symm).ne_of_adj hbp.1) hbp.2.1).val (mkCPad r) =
      mkCPad (padMate r) := by
  have h1 : listRank pref (mkCPad r) (μ.val (mkCPad r)) = 1 := by
    rw [hr]; exact cleanExt_pad_mate_rank he r
  have h2 : listRank pref (mkCPad (padMate r)) (μ.val (mkCPad (padMate r))) = 1 := by
    have hrm : μ.val (mkCPad (padMate r)) = mkCPad r := by rw [← hr, μ.property]
    rw [hrm]; simpa [padMate_padMate] using cleanExt_pad_mate_rank he (padMate r)
  have hri : mkCPad r ≠ i := fun h => by
    have hpos := cleanExt_rank_pos he hbp.1; have := hbp.2.2.1; rw [← h] at hpos this; rw [h1] at this; omega
  have hrj : mkCPad r ≠ j := fun h => by
    have hpos := cleanExt_rank_pos he hbp.1.symm; have := hbp.2.2.2; rw [← h] at hpos this; rw [h1] at this; omega
  have hmi : mkCPad r ≠ μ.val i := fun h => by
    have hpos := cleanExt_rank_pos he hbp.1
    have hi : i = mkCPad (padMate r) := by have := congrArg μ.val h; rw [μ.property, hr] at this; exact this.symm
    have := hbp.2.2.1; rw [hi] at hpos this; rw [h2] at this; omega
  have hmj : mkCPad r ≠ μ.val j := fun h => by
    have hpos := cleanExt_rank_pos he hbp.1.symm
    have hj : j = mkCPad (padMate r) := by have := congrArg μ.val h; rw [μ.property, hr] at this; exact this.symm
    have := hbp.2.2.2; rw [hj] at hpos this; rw [h2] at this; omega
  rw [blockingMove_apply_other μ _ _ hri hrj hmi hmj, hr]

/-- **Stage 1 (Pad Stabilization)**: from any acceptable matching `μ₀`, we can reach an acceptable
matching `μ₁` where every pad is matched to a distinct pad and no two pads `k`-block `μ₁`. -/
theorem stage1_pads {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    ∀ (μ₀ : Matching (CleanV φ k)),
      IsAcceptable (listGraph pref he.irrefl he.symm) μ₀ →
      ∃ μ₁ : Matching (CleanV φ k),
        KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ₀ μ₁ ∧
        IsAcceptable (listGraph pref he.irrefl he.symm) μ₁ ∧
        (∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ₁.val (mkCPad p) = mkCPad q) ∧
        (∀ p q : PadV k,
          ¬ IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ₁
              (mkCPad p) (mkCPad q)) := by
  classical
  let G := listGraph pref he.irrefl he.symm
  let rank := listRank pref
  let mSet : Matching (CleanV φ k) → Finset (PadV k) := fun μ =>
    Finset.univ.filter fun p => μ.val (mkCPad p) = mkCPad (padMate p)
  have haux : ∀ (n : ℕ) (μ : Matching (CleanV φ k)),
      Fintype.card (PadV k) - (mSet μ).card ≤ n → IsAcceptable G μ →
      ∃ μ₁, KReachable G rank k μ μ₁ ∧ IsAcceptable G μ₁ ∧
        (∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ₁.val (mkCPad p) = mkCPad q) ∧
        (∀ p q : PadV k, ¬ IsKBlockingPair G rank k μ₁ (mkCPad p) (mkCPad q)) := by
    intro n
    induction n with
    | zero =>
      intro μ hle hacc
      have hall : ∀ p : PadV k, μ.val (mkCPad p) = mkCPad (padMate p) := fun p => by
        have hcard : (mSet μ).card = Fintype.card (PadV k) := by
          have := Finset.card_le_univ (mSet μ); omega
        have heq : mSet μ = Finset.univ := Finset.eq_univ_of_card _ hcard
        have hp : p ∈ mSet μ := heq ▸ Finset.mem_univ p
        exact (Finset.mem_filter.mp hp).2
      refine ⟨μ, Relation.ReflTransGen.refl, hacc,
        fun p => ⟨padMate p, padMate_ne p, hall p⟩, fun p q hbp => ?_⟩
      have h1 : rank (mkCPad p) (μ.val (mkCPad p)) = 1 := by
        rw [hall p]; exact cleanExt_pad_mate_rank he p
      have hpos : 1 ≤ rank (mkCPad p) (mkCPad q) := cleanExt_rank_pos he hbp.1
      have := hbp.2.2.1; omega
    | succ n ih =>
      intro μ hle hacc
      have hstep_inc : ∀ {μ' : Matching (CleanV φ k)} (hacc' : IsAcceptable G μ')
          (hsub : mSet μ ⊆ mSet μ') {p : PadV k}
          (hbp : IsKBlockingPair G rank k μ' (mkCPad p) (mkCPad (padMate p))),
          Fintype.card (PadV k) - (mSet (blockingMove μ' (G.ne_of_adj hbp.1) hbp.2.1)).card ≤ n := by
        intro μ' _ hsub p hbp
        let μ'' := blockingMove μ' (G.ne_of_adj hbp.1) hbp.2.1
        have hsub' : mSet μ' ⊆ mSet μ'' := fun r hr =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            kStep_preserves_pad_mate hk he hbp (Finset.mem_filter.mp hr).2⟩
        have hpin : p ∈ mSet μ'' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, blockingMove_apply_left μ' _ _⟩
        have hpnot : p ∉ mSet μ' := fun hp => hbp.2.1 (Finset.mem_filter.mp hp).2
        have hlt : (mSet μ').card < (mSet μ'').card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', fun heq => hpnot (heq ▸ hpin)⟩)
        have hle1 : (mSet μ).card ≤ (mSet μ').card := Finset.card_le_card hsub
        have hle2 : (mSet μ'').card ≤ Fintype.card (PadV k) := Finset.card_le_univ _
        change Fintype.card (PadV k) - (mSet μ'').card ≤ n; omega
      by_cases hmate : ∃ p : PadV k, IsKBlockingPair G rank k μ (mkCPad p) (mkCPad (padMate p))
      · obtain ⟨p, hbp⟩ := hmate
        let μ' := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
        have hacc' : IsAcceptable G μ' := blockingMove_isAcceptable hacc hbp.1 hbp.2.1
        obtain ⟨μ₁, hr, ha, hc, hs⟩ := ih μ' (hstep_inc hacc (Finset.Subset.refl _) hbp) hacc'
        exact ⟨μ₁, Relation.ReflTransGen.head (kStep_of_bp hacc hbp) hr, ha, hc, hs⟩
      · push_neg at hmate
        have hcont := clean_pad_containment_of_no_mate_block hk he hacc hmate
        by_cases hpp : ∃ p q : PadV k, IsKBlockingPair G rank k μ (mkCPad p) (mkCPad q)
        · obtain ⟨p, q, hbp⟩ := hpp
          let μ' := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
          have hacc' : IsAcceptable G μ' := blockingMove_isAcceptable hacc hbp.1 hbp.2.1
          have hsub : mSet μ ⊆ mSet μ' := fun r hr =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              kStep_preserves_pad_mate hk he hbp (Finset.mem_filter.mp hr).2⟩
          obtain ⟨u, hune, hu⟩ := hcont p
          have husingle : μ'.val (mkCPad u) = mkCPad u := by
            have h1 : μ'.val (μ.val (mkCPad p)) = μ.val (mkCPad p) :=
              blockingMove_apply_old_left μ (G.ne_of_adj hbp.1) hbp.2.1
                (by rw [hu]; intro h; exact hune (Sum.inl.inj (Sum.inr.inj h)))
            rw [hu] at h1; exact h1
          have hmate' : ∃ p' : PadV k, IsKBlockingPair G rank k μ' (mkCPad p') (mkCPad (padMate p')) := by
            by_contra hno; push_neg at hno
            obtain ⟨w, hwne, hw⟩ := clean_pad_containment_of_no_mate_block hk he hacc' hno u
            rw [husingle] at hw; exact hwne (Sum.inl.inj (Sum.inr.inj hw.symm))
          obtain ⟨p', hbp'⟩ := hmate'
          let μ'' := blockingMove μ' (G.ne_of_adj hbp'.1) hbp'.2.1
          have hacc'' : IsAcceptable G μ'' := blockingMove_isAcceptable hacc' hbp'.1 hbp'.2.1
          obtain ⟨μ₁, hr, ha, hc, hs⟩ := ih μ'' (hstep_inc hacc' hsub hbp') hacc''
          exact ⟨μ₁,
            Relation.ReflTransGen.head (kStep_of_bp hacc hbp)
              (Relation.ReflTransGen.head (kStep_of_bp hacc' hbp') hr), ha, hc, hs⟩
        · push_neg at hpp
          exact ⟨μ, Relation.ReflTransGen.refl, hacc, hcont, hpp⟩
  exact fun μ₀ hacc₀ => haux _ μ₀ le_rfl hacc₀

/-- Stage-1 invariant: matching is acceptable, every pad is matched to a distinct pad,
and no two pads `k`-block `μ`. -/
def PadsLocked {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    (pref : CleanV φ k → List (CleanV φ k)) (he : CleanExt φ hk pref)
    (μ : Matching (CleanV φ k)) : Prop :=
  IsAcceptable (listGraph pref he.irrefl he.symm) μ ∧
  (∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkCPad p) = mkCPad q) ∧
  (∀ p q : PadV k,
    ¬ IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ (mkCPad p) (mkCPad q))

/-- Target cleaner state for Stage 3 (Vacuum): `r₀, r₁` single and `r₂ ↔ r₃`. -/
def VacuumReady {φ : Formula} {k : ℕ} (μ : Matching (CleanV φ k)) : Prop :=
  μ.val (mkCln 0) = mkCln 0 ∧ μ.val (mkCln 1) = mkCln 1 ∧ μ.val (mkCln 2) = mkCln 3

private theorem padsLocked_nonpad_partner {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} {he : CleanExt φ hk pref}
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    {x : CleanV φ k} (hx : ∀ p : PadV k, x ≠ mkCPad p) :
    ∀ p : PadV k, μ.val x ≠ mkCPad p := fun p heq => by
  obtain ⟨q, _, hq⟩ := hl.2.1 p
  have := congrArg μ.val heq; rw [μ.property, hq] at this; exact hx q this

private theorem padsLocked_of_nonpad_step {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} {he : CleanExt φ hk pref}
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    {i j : CleanV φ k} (hi : ∀ p : PadV k, i ≠ mkCPad p) (hj : ∀ p : PadV k, j ≠ mkCPad p)
    (hbp : IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ i j) :
    PadsLocked pref he (blockingMove μ ((listGraph pref he.irrefl he.symm).ne_of_adj hbp.1) hbp.2.1) := by
  let μ' := blockingMove μ ((listGraph pref he.irrefl he.symm).ne_of_adj hbp.1) hbp.2.1
  have hpad_eq : ∀ p : PadV k, μ'.val (mkCPad p) = μ.val (mkCPad p) := fun p =>
    blockingMove_apply_other μ _ _ (fun h => hi p h.symm) (fun h => hj p h.symm)
      (fun h => padsLocked_nonpad_partner hl hi p h.symm)
      (fun h => padsLocked_nonpad_partner hl hj p h.symm)
  refine ⟨blockingMove_isAcceptable hl.1 hbp.1 hbp.2.1,
    fun p => by rw [hpad_eq p]; exact hl.2.1 p,
    fun p q h => hl.2.2 p q ⟨h.1, by rw [← hpad_eq p]; exact h.2.1,
      by rw [← hpad_eq p]; exact h.2.2.1, by rw [← hpad_eq q]; exact h.2.2.2⟩⟩

private theorem padsLocked_no_pad_nonpad_bp {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} {he : CleanExt φ hk pref}
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (p : PadV k) {y : CleanV φ k} (hy : ∀ q : PadV k, y ≠ mkCPad q) :
    ¬ IsKBlockingPair (listGraph pref he.irrefl he.symm) (listRank pref) k μ (mkCPad p) y := by
  intro hbp
  obtain ⟨q, hqne, hq⟩ := hl.2.1 p
  have hpo : mkPad q ∈ padOnlyPref φ hk p := mem_padOnlyPref_of_ne φ hk hqne
  have hm1 : mkCPad q ∈ cleanBasePref φ hk (mkCPad p) := by
    simp only [cleanBasePref, mkCPad]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hpo, rfl⟩))
  have hrq : listRank pref (mkCPad p) (mkCPad q) ≤ (padOnlyPref φ hk p).length := by
    rw [cleanExt_rank_of_mem_base he hm1]
    have hcb : cleanBasePref φ hk (mkCPad p) =
        (padOnlyPref φ hk p).map mkCV ++ (allCln ++ cReals φ k) := by
      simp [cleanBasePref, List.append_assoc]
    rw [hcb, posOf_append_left (List.mem_map.mpr ⟨_, hpo, rfl⟩),
      posOf_map_inj (f := @mkCV φ k) Sum.inr_injective]
    have := posOf_lt_length_of_mem hpo; omega
  have hnot : y ∉ (padOnlyPref φ hk p).map (@mkCV φ k) := by
    intro hm; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q', _, rfl⟩ := padOnlyPref_mem_isPad φ hk hz; exact hy q' rfl
  have hry : (padOnlyPref φ hk p).length + 1 ≤ listRank pref (mkCPad p) y := by
    have hge := cleanExt_rank_ge_of_prefix he (x := mkCPad p) (z := y)
      (l₁ := (padOnlyPref φ hk p).map mkCV) (l₂ := allCln ++ cReals φ k)
      (by simp [cleanBasePref, List.append_assoc]) (Or.inr hbp.1) hnot
    rw [List.length_map] at hge; exact hge
  have := hbp.2.2.1; rw [hq] at this; omega

-- Additional cleaner & real rank facts for Stages 2–4
private theorem cleanExt_r0_real_bounds {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) :
    2 * k + 2 ≤ listRank pref (mkCln 0) (mkCReal r) ∧
      listRank pref (mkCln 0) (mkCReal r) ≤ 2 * k + 1 + (allReals φ k).length := by
  have hr_mem : (Sum.inr r : V φ k) ∈ allReals φ k := (mem_allReals_iff φ k _).mpr (fun _ h => by cases h)
  have hm : mkCReal (k := k) r ∈ cReals φ k := List.mem_map.mpr ⟨_, hr_mem, rfl⟩
  have hcb : cleanBasePref φ hk (mkCln 0) =
      ([mkCln 1, mkCln 2] ++ cP0 φ k ++ [mkCln 3] ++ cP1 φ k) ++ (cReals φ k ++ cP2 φ k) := by
    simp [cleanBasePref, List.append_assoc]
  have hnot : mkCReal (k := k) r ∉ [mkCln 1, mkCln 2] ++ cP0 φ k ++ [mkCln 3] ++ cP1 φ k := by
    simp [mkCln, mkCReal, not_mem_cP0 (z := mkCReal r) (fun _ h => by cases h),
      not_mem_cP1 (z := mkCReal r) (fun _ h => by cases h)]
  have hmem_cb : mkCReal (k := k) r ∈ cleanBasePref φ hk (mkCln 0) := by
    rw [hcb]; exact List.mem_append_right _ (List.mem_append_left _ hm)
  rw [cleanExt_rank_of_mem_base he hmem_cb, hcb, posOf_append_right hnot,
    posOf_append_left hm]
  have hlt := posOf_lt_length_of_mem hm
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1, cReals,
    List.length_map, padP0_length φ hk, padP1_length φ hk] at hlt ⊢
  omega

private theorem cleanExt_r0_self_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    4 * k + 2 + (allReals φ k).length ≤ listRank pref (mkCln 0) (mkCln 0) := by
  have hge := cleanExt_rank_ge_of_not_mem_base he (x := mkCln 0) (y := mkCln 0)
    (Or.inl rfl) (not_mem_cleanBasePref_self φ hk _)
  simp only [cleanBasePref, List.length_append, List.length_cons, List.length_nil, cP0, cP1, cP2,
    cReals, List.length_map, padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hge
  omega

private theorem cleanExt_r1_r2 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 1) (mkCln 2) = 1 :=
  cleanExt_rank_of_split he (x := mkCln 1) (y := mkCln 2) (l₁ := [])
    (l₂ := cP0 φ k ++ (cReals φ k ++ (cP1 φ k ++ mkCln 0 :: cP2 φ k)))
    (by simp [cleanBasePref, List.append_assoc]) (by simp)

private theorem cleanExt_r1_r0 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 1) (mkCln 0) = 2 * k + (allReals φ k).length := by
  have h := cleanExt_rank_of_split he (x := mkCln 1) (y := mkCln 0)
    (l₁ := [mkCln 2] ++ cP0 φ k ++ cReals φ k ++ cP1 φ k) (l₂ := cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [mkCln, not_mem_cP0 (z := mkCln 0) (fun _ h => by cases h),
      not_mem_cP1 (z := mkCln 0) (fun _ h => by cases h), cReals])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1, cReals,
    List.length_map, padP0_length φ hk, padP1_length φ hk] at h; omega

private theorem cleanExt_r1_real_bounds {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) :
    k + 1 ≤ listRank pref (mkCln 1) (mkCReal r) ∧
      listRank pref (mkCln 1) (mkCReal r) ≤ k + (allReals φ k).length := by
  have hr_mem : (Sum.inr r : V φ k) ∈ allReals φ k := (mem_allReals_iff φ k _).mpr (fun _ h => by cases h)
  have hm : mkCReal (k := k) r ∈ cReals φ k := List.mem_map.mpr ⟨_, hr_mem, rfl⟩
  have hcb : cleanBasePref φ hk (mkCln 1) =
      ([mkCln 2] ++ cP0 φ k) ++ (cReals φ k ++ (cP1 φ k ++ [mkCln 0] ++ cP2 φ k)) := by
    simp [cleanBasePref, List.append_assoc]
  have hnot : mkCReal (k := k) r ∉ [mkCln 2] ++ cP0 φ k := by
    simp [mkCln, mkCReal, not_mem_cP0 (z := mkCReal r) (fun _ h => by cases h)]
  have hmem_cb : mkCReal (k := k) r ∈ cleanBasePref φ hk (mkCln 1) := by
    rw [hcb]; exact List.mem_append_right _ (List.mem_append_left _ hm)
  rw [cleanExt_rank_of_mem_base he hmem_cb, hcb, posOf_append_right hnot, posOf_append_left hm]
  have hlt := posOf_lt_length_of_mem hm
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, cReals,
    List.length_map, padP0_length φ hk] at hlt ⊢
  omega

private theorem cleanExt_r1_other_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {z : CleanV φ k} (hacc : z = mkCln 1 ∨ z ∈ pref (mkCln 1))
    (hne2 : z ≠ mkCln 2) (hnp : ∀ p : PadV k, z ≠ mkCPad p) :
    k + 1 ≤ listRank pref (mkCln 1) z := by
  have hge := cleanExt_rank_ge_of_prefix he (x := mkCln 1) (z := z)
    (l₁ := [mkCln 2] ++ cP0 φ k) (l₂ := cReals φ k ++ cP1 φ k ++ [mkCln 0] ++ cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc]) hacc (by simp [hne2, not_mem_cP0 hnp])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
    padP0_length φ hk] at hge; omega

private theorem cleanExt_r1_self_or_r3_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {z : CleanV φ k} (hacc : z = mkCln 1 ∨ z ∈ pref (mkCln 1))
    (hz : z = mkCln 1 ∨ z = mkCln 3) :
    4 * k + 1 + (allReals φ k).length ≤ listRank pref (mkCln 1) z := by
  have hnot : z ∉ cleanBasePref φ hk (mkCln 1) := by
    rcases hz with rfl | rfl
    · exact not_mem_cleanBasePref_self φ hk _
    · rw [(cleanBasePref_cln_perm φ hk 1).mem_iff, mem_clnPermList_cln_iff]; decide
  have hge := cleanExt_rank_ge_of_not_mem_base he hacc hnot
  simp only [cleanBasePref, List.length_append, List.length_cons, List.length_nil, cP0, cP1, cP2,
    cReals, List.length_map, padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hge
  omega

private theorem cleanExt_r2_r1 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref) :
    listRank pref (mkCln 2) (mkCln 1) = 2 * k + 1 := by
  have h := cleanExt_rank_of_split he (x := mkCln 2) (y := mkCln 1)
    (l₁ := [mkCln 3] ++ cP0 φ k ++ [mkCln 0] ++ cP1 φ k) (l₂ := cP2 φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [mkCln, not_mem_cP0 (z := mkCln 1) (fun _ h => by cases h),
      not_mem_cP1 (z := mkCln 1) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1, List.length_map,
    padP0_length φ hk, padP1_length φ hk] at h; omega

private theorem cleanExt_r2_not_cln_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {z : CleanV φ k} (hacc : z = mkCln 2 ∨ z ∈ pref (mkCln 2))
    (hne3 : z ≠ mkCln 3) (hne0 : z ≠ mkCln 0) (hne1 : z ≠ mkCln 1)
    (hnp : ∀ p : PadV k, z ≠ mkCPad p) :
    4 * k + 2 ≤ listRank pref (mkCln 2) z := by
  have hnot : z ∉ cleanBasePref φ hk (mkCln 2) := by
    rw [(cleanBasePref_cln_perm φ hk 2).mem_iff]
    simp only [clnPermList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro (⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩)
    · rcases ha with rfl | rfl | rfl
      · exact hne3 rfl
      · exact hne0 rfl
      · exact hne1 rfl
    · obtain ⟨p, rfl⟩ := (mem_padList_iff φ k v).mp hv; exact hnp p rfl
  have hge := cleanExt_rank_ge_of_not_mem_base he hacc hnot
  simp only [cleanBasePref, List.length_append, List.length_cons, List.length_nil, cP0, cP1, cP2,
    List.length_map, padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hge
  omega

private theorem cleanExt_r3_not_cln_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {z : CleanV φ k} (hacc : z = mkCln 3 ∨ z ∈ pref (mkCln 3))
    (hne0 : z ≠ mkCln 0) (hne2 : z ≠ mkCln 2) (hnp : ∀ p : PadV k, z ≠ mkCPad p) :
    4 * k + 1 ≤ listRank pref (mkCln 3) z := by
  have hnot : z ∉ cleanBasePref φ hk (mkCln 3) := by
    rw [(cleanBasePref_cln_perm φ hk 3).mem_iff]
    simp only [clnPermList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro (⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩)
    · rcases ha with rfl | rfl
      · exact hne0 rfl
      · exact hne2 rfl
    · obtain ⟨p, rfl⟩ := (mem_padList_iff φ k v).mp hv; exact hnp p rfl
  have hge := cleanExt_rank_ge_of_not_mem_base he hacc hnot
  simp only [cleanBasePref, List.length_append, List.length_cons, List.length_nil, cP0, cP1, cP2,
    List.length_map, padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hge
  omega

private theorem cleanExt_real_r0 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) :
    listRank pref (mkCReal r) (mkCln 0) = 1 :=
  cleanExt_rank_of_split he (x := mkCReal r) (y := mkCln 0) (l₁ := [])
    (l₂ := cPb φ k ++ ((realCorePref φ k r).map mkCV ++ mkCln 1 :: cP2' φ k))
    (by simp [cleanBasePref, List.append_assoc]) (by simp)

private theorem cleanExt_real_r1 {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) :
    listRank pref (mkCReal r) (mkCln 1) = k + (realCorePref φ k r).length + 1 := by
  have h := cleanExt_rank_of_split he (x := mkCReal r) (y := mkCln 1)
    (l₁ := [mkCln 0] ++ cPb φ k ++ (realCorePref φ k r).map mkCV) (l₂ := cP2' φ k)
    (by simp [cleanBasePref, List.append_assoc])
    (by simp [mkCln, cPb, mkCV])
  simp only [List.length_append, List.length_cons, List.length_nil, cPb, List.length_map,
    padPb_length φ hk] at h; omega

private theorem cleanExt_real_nonr0_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) {z : CleanV φ k}
    (hacc : z = mkCReal r ∨ z ∈ pref (mkCReal r))
    (hne0 : z ≠ mkCln 0) (hnp : ∀ p : PadV k, z ≠ mkCPad p) :
    k + 1 ≤ listRank pref (mkCReal r) z := by
  have hnot : z ∉ [mkCln 0] ++ cPb φ k := by
    simp only [List.mem_append, List.mem_singleton, cPb, List.mem_map]
    rintro (rfl | ⟨v, hv, rfl⟩)
    · exact hne0 rfl
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad (List.mem_of_mem_take hv); exact hnp p rfl
  have hge := cleanExt_rank_ge_of_prefix he (x := mkCReal r) (z := z)
    (l₁ := [mkCln 0] ++ cPb φ k) (l₂ := (realCorePref φ k r).map mkCV ++ [mkCln 1] ++ cP2' φ k)
    (by simp [cleanBasePref, List.append_assoc]) hacc hnot
  simp only [List.length_append, List.length_cons, List.length_nil, cPb, List.length_map,
    padPb_length φ hk] at hge; omega

private theorem cleanExt_real_self_ge {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r : VarV φ ⊕ ClauseV φ) :
    (realCorePref φ k r).length + 2 * k + 3 ≤ listRank pref (mkCReal r) (mkCReal r) :=
  cleanExt_real_noncore_rank_ge he r r (Or.inl rfl) (fun h =>
    not_mem_basePref_self φ hk (Sum.inr r) (by rw [basePref_real_eq]; exact List.mem_append_left _ h))

private theorem blockingMove_apply_old_right {α : Type*} [DecidableEq α]
    (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hnj : μ.val j ≠ j) :
    (blockingMove μ hij hneq).val (μ.val j) = μ.val j := by
  have hni : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.property])
  simp [blockingMove, blockingMoveFun, hni, hnj]

private theorem wake_from_r3_r0_r1_r2 {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (h30 : μ.val (mkCln 3) = mkCln 0) (h12 : μ.val (mkCln 1) = mkCln 2) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' := by
  let G := listGraph pref he.irrefl he.symm
  have h03 : μ.val (mkCln 0) = mkCln 3 := by rw [← h30, μ.property]
  have h21 : μ.val (mkCln 2) = mkCln 1 := by rw [← h12, μ.property]
  -- Step 1: {r₀, r₂}
  have hbp1 : IsKBlockingPair G (listRank pref) k μ (mkCln 0) (mkCln 2) := by
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h03]; simp [mkCln],
      by rw [h03, cleanExt_r0_r2 he, cleanExt_r0_r3 he]; omega,
      by rw [h21, cleanExt_r2_r0 he, cleanExt_r2_r1 he]; omega⟩
  let μ₁ := blockingMove μ (G.ne_of_adj hbp1.1) hbp1.2.1
  have hl₁ : PadsLocked pref he μ₁ :=
    padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp1
  have h1_20 : μ₁.val (mkCln 2) = mkCln 0 := blockingMove_apply_right μ _ _
  have h1_33 : μ₁.val (mkCln 3) = mkCln 3 := by
    have h := blockingMove_apply_old_left μ (G.ne_of_adj hbp1.1) hbp1.2.1 (by rw [h03]; simp [mkCln])
    change μ₁.val (μ.val (mkCln 0)) = μ.val (mkCln 0) at h; rw [h03] at h; exact h
  have h1_11 : μ₁.val (mkCln 1) = mkCln 1 := by
    have h := blockingMove_apply_old_right μ (G.ne_of_adj hbp1.1) hbp1.2.1 (by rw [h21]; simp [mkCln])
    change μ₁.val (μ.val (mkCln 2)) = μ.val (mkCln 2) at h; rw [h21] at h; exact h
  -- Step 2: {r₂, r₃}
  have hbp2 : IsKBlockingPair G (listRank pref) k μ₁ (mkCln 2) (mkCln 3) := by
    have hr33 : 4 * k + 1 ≤ listRank pref (mkCln 3) (mkCln 3) :=
      cleanExt_r3_not_cln_ge he (Or.inl rfl) (by simp [mkCln]) (by simp [mkCln]) (fun _ h => by cases h)
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h1_20]; simp [mkCln],
      by rw [h1_20, cleanExt_r2_r3 he, cleanExt_r2_r0 he]; omega,
      by rw [h1_33, cleanExt_r3_r2 he]; omega⟩
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hbp2.1) hbp2.2.1
  have hl₂ : PadsLocked pref he μ₂ :=
    padsLocked_of_nonpad_step hl₁ (fun _ h => by cases h) (fun _ h => by cases h) hbp2
  have h2_00 : μ₂.val (mkCln 0) = mkCln 0 := by
    have h := blockingMove_apply_old_left μ₁ (G.ne_of_adj hbp2.1) hbp2.2.1 (by rw [h1_20]; simp [mkCln])
    change μ₂.val (μ₁.val (mkCln 2)) = μ₁.val (mkCln 2) at h; rw [h1_20] at h; exact h
  have h2_11 : μ₂.val (mkCln 1) = mkCln 1 := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp [mkCln]) (by simp [mkCln])
      (by rw [h1_20]; simp [mkCln]) (by rw [h1_33]; simp [mkCln]), h1_11]
  have h2_23 : μ₂.val (mkCln 2) = mkCln 3 := blockingMove_apply_left μ₁ _ _
  exact ⟨μ₂, Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp1)
    (Relation.ReflTransGen.single (kStep_of_bp hl₁.1 hbp2)), hl₂, ⟨h2_00, h2_11, h2_23⟩⟩

private theorem wake_from_r3_r0 {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (h30 : μ.val (mkCln 3) = mkCln 0) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' := by
  let G := listGraph pref he.irrefl he.symm
  by_cases h12 : μ.val (mkCln 1) = mkCln 2
  · exact wake_from_r3_r0_r1_r2 hk he hl h30 h12
  · have h03 : μ.val (mkCln 0) = mkCln 3 := by rw [← h30, μ.property]
    have h2ne1 : μ.val (mkCln 2) ≠ mkCln 1 := fun h => h12 (by rw [← h, μ.property])
    have h2ne0 : μ.val (mkCln 2) ≠ mkCln 0 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h03] at this; simp [mkCln] at this
    have h2ne3 : μ.val (mkCln 2) ≠ mkCln 3 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h30] at this; simp [mkCln] at this
    have hr1 : k + 1 ≤ listRank pref (mkCln 1) (μ.val (mkCln 1)) :=
      cleanExt_r1_other_ge he (hl.1 (mkCln 1)) h12 (padsLocked_nonpad_partner hl (x := mkCln 1) (fun _ h => by cases h))
    have hr2 : 4 * k + 2 ≤ listRank pref (mkCln 2) (μ.val (mkCln 2)) :=
      cleanExt_r2_not_cln_ge he (hl.1 (mkCln 2)) h2ne3 h2ne0 h2ne1
        (padsLocked_nonpad_partner hl (x := mkCln 2) (fun _ h => by cases h))
    have hbp : IsKBlockingPair G (listRank pref) k μ (mkCln 1) (mkCln 2) :=
      ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]), h12,
        by rw [cleanExt_r1_r2 he]; omega, by rw [cleanExt_r2_r1 he]; omega⟩
    let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
    have hl₁ : PadsLocked pref he μ₁ :=
      padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp
    have h1_30 : μ₁.val (mkCln 3) = mkCln 0 := by
      have h1ne3 : mkCln 3 ≠ μ.val (mkCln 1) := fun h => by
        have := congrArg μ.val h.symm; rw [μ.property, h30] at this; simp [mkCln] at this
      rw [blockingMove_apply_other μ _ _ (by simp [mkCln]) (by simp [mkCln]) h1ne3 h2ne3.symm, h30]
    have h1_12 : μ₁.val (mkCln 1) = mkCln 2 := blockingMove_apply_left μ _ _
    obtain ⟨μ', hr', hl', hv'⟩ := wake_from_r3_r0_r1_r2 hk he hl₁ h1_30 h1_12
    exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv'⟩

private theorem wake_from_r2_r3_not_r0_r1 {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (h23 : μ.val (mkCln 2) = mkCln 3) (h0ne1 : μ.val (mkCln 0) ≠ mkCln 1) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' := by
  let G := listGraph pref he.irrefl he.symm
  by_cases hv : μ.val (mkCln 0) = mkCln 0 ∧ μ.val (mkCln 1) = mkCln 1
  · exact ⟨μ, Relation.ReflTransGen.refl, hl, ⟨hv.1, hv.2, h23⟩⟩
  · have h32 : μ.val (mkCln 3) = mkCln 2 := by rw [← h23, μ.property]
    have h0ne2 : μ.val (mkCln 0) ≠ mkCln 2 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h23] at this; simp [mkCln] at this
    have h0ne3 : μ.val (mkCln 0) ≠ mkCln 3 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h32] at this; simp [mkCln] at this
    have h0np : ∀ p : PadV k, μ.val (mkCln 0) ≠ mkCPad p :=
      padsLocked_nonpad_partner hl (x := mkCln 0) (fun _ h => by cases h)
    have hr0 : 2 * k + 2 ≤ listRank pref (mkCln 0) (μ.val (mkCln 0)) := by
      have hge := cleanExt_rank_ge_of_prefix he (x := mkCln 0) (z := μ.val (mkCln 0))
        (l₁ := [mkCln 1, mkCln 2] ++ cP0 φ k ++ [mkCln 3] ++ cP1 φ k) (l₂ := cReals φ k ++ cP2 φ k)
        (by simp [cleanBasePref, List.append_assoc]) (hl.1 (mkCln 0))
        (by simp [h0ne1, h0ne2, h0ne3, not_mem_cP0 h0np, not_mem_cP1 h0np])
      simp only [List.length_append, List.length_cons, List.length_nil, cP0, cP1, List.length_map,
        padP0_length φ hk, padP1_length φ hk] at hge; omega
    have hbp : IsKBlockingPair G (listRank pref) k μ (mkCln 3) (mkCln 0) :=
      ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
        by rw [h32]; simp [mkCln],
        by rw [h32, cleanExt_r3_r0 he, cleanExt_r3_r2 he]; omega,
        by rw [cleanExt_r0_r3 he]; omega⟩
    let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
    have hl₁ : PadsLocked pref he μ₁ :=
      padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp
    obtain ⟨μ', hr', hl', hv'⟩ := wake_from_r3_r0 hk he hl₁ (blockingMove_apply_left μ _ _)
    exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv'⟩

private theorem wake_from_sleeping_single_real {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (h01 : μ.val (mkCln 0) = mkCln 1) (h23 : μ.val (mkCln 2) = mkCln 3)
    {r : VarV φ ⊕ ClauseV φ} (hr : μ.val (mkCReal r) = mkCReal r) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' := by
  let G := listGraph pref he.irrefl he.symm
  have h10 : μ.val (mkCln 1) = mkCln 0 := by rw [← h01, μ.property]
  have hbp : IsKBlockingPair G (listRank pref) k μ (mkCln 1) (mkCReal r) := by
    have hadj : G.Adj (mkCln 1) (mkCReal r) :=
      cleanExt_mem_of_mem_base he (by
        simp only [cleanBasePref, List.mem_append, cReals, List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Sum.inr r, (mem_allReals_iff φ k _).mpr (fun _ h => by cases h), rfl⟩))))
    have hr1 := (cleanExt_r1_real_bounds he r).2
    have hr10 := cleanExt_r1_r0 he
    have hrr1 := cleanExt_real_r1 he r
    have hrr := cleanExt_real_self_ge he r
    refine ⟨hadj, by rw [h10]; simp [mkCln, mkCReal],
      by rw [h10]; omega, by rw [hr]; omega⟩
  let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
  have hl₁ : PadsLocked pref he μ₁ :=
    padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp
  have h1_23 : μ₁.val (mkCln 2) = mkCln 3 := by
    rw [blockingMove_apply_other μ _ _ (by simp [mkCln]) (by simp [mkCln, mkCReal])
      (by rw [h10]; simp [mkCln]) (by rw [hr]; simp [mkCln, mkCReal]), h23]
  have h1_00 : μ₁.val (mkCln 0) = mkCln 0 := by
    have h := blockingMove_apply_old_left μ (G.ne_of_adj hbp.1) hbp.2.1 (by rw [h10]; simp [mkCln])
    change μ₁.val (μ.val (mkCln 1)) = μ.val (mkCln 1) at h; rw [h10] at h; exact h
  obtain ⟨μ', hr', hl', hv'⟩ := wake_from_r2_r3_not_r0_r1 hk he hl₁ h1_23 (by rw [h1_00]; simp [mkCln])
  exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv'⟩

/-- **Stage 2 (Wake-Up)**: from any pad-locked matching, either reach a `k`-stable matching
immediately or reach a pad-locked `VacuumReady` matching (`r₀, r₁` single and `r₂ ↔ r₃`). -/
theorem stage2_wake {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ) :
    (∃ μ' : Matching (CleanV φ k),
        KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
        IsKStable (listGraph pref he.irrefl he.symm) (listRank pref) k μ') ∨
      (∃ μ' : Matching (CleanV φ k),
        KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
        PadsLocked pref he μ' ∧ VacuumReady μ') := by
  let G := listGraph pref he.irrefl he.symm
  have hsleep : ∀ (μs : Matching (CleanV φ k)), PadsLocked pref he μs →
      μs.val (mkCln 0) = mkCln 1 → μs.val (mkCln 2) = mkCln 3 →
      (∃ μ', KReachable G (listRank pref) k μs μ' ∧ IsKStable G (listRank pref) k μ') ∨
        (∃ μ', KReachable G (listRank pref) k μs μ' ∧ PadsLocked pref he μ' ∧ VacuumReady μ') := by
    intro μs hls h01 h23
    by_cases hstab : IsKStable G (listRank pref) k μs
    · exact Or.inl ⟨μs, Relation.ReflTransGen.refl, hstab⟩
    · right
      have h10 : μs.val (mkCln 1) = mkCln 0 := by rw [← h01, μs.property]
      have h32 : μs.val (mkCln 3) = mkCln 2 := by rw [← h23, μs.property]
      by_cases hsingle : ∃ r : VarV φ ⊕ ClauseV φ, μs.val (mkCReal r) = mkCReal r
      · obtain ⟨r, hr⟩ := hsingle
        exact wake_from_sleeping_single_real hk he hls h01 h23 hr
      · push_neg at hsingle
        have hex : ∃ a b : CleanV φ k, IsKBlockingPair G (listRank pref) k μs a b := by
          by_contra hno; push_neg at hno; exact hstab ⟨hls.1, hno⟩
        obtain ⟨a, b, hbp⟩ := hex
        have hno_pad : ∀ x y, IsKBlockingPair G (listRank pref) k μs x y → ∀ p : PadV k, x ≠ mkCPad p := by
          intro x y hxy p hx; subst hx
          rcases y with i | (q | r)
          · exact padsLocked_no_pad_nonpad_bp hk hls p (fun _ h => by cases h) hxy
          · exact hls.2.2 p q hxy
          · exact padsLocked_no_pad_nonpad_bp hk hls p (fun _ h => by cases h) hxy
        have hno_r0 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μs (mkCln 0) y := fun y h => by
          have hpos := cleanExt_rank_pos he h.1
          have := h.2.2.1; rw [h01, cleanExt_r0_r1 he] at this; omega
        have hno_r2 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μs (mkCln 2) y := fun y h => by
          have hpos := cleanExt_rank_pos he h.1
          have := h.2.2.1; rw [h23, cleanExt_r2_r3 he] at this; omega
        have hno_r3 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μs (mkCln 3) y := fun y h => by
          have hynp : ∀ p : PadV k, y ≠ mkCPad p := hno_pad y (mkCln 3) ⟨h.1.symm,
            fun heq => h.2.1 (by rw [← heq, μs.property]), h.2.2.2, h.2.2.1⟩
          have hyne0 : y ≠ mkCln 0 := fun hy => by
            subst hy
            exact hno_r0 (mkCln 3) ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μs.property]),
              h.2.2.2, h.2.2.1⟩
          have hyne2 : y ≠ mkCln 2 := fun hy => h.2.1 (by rw [h32, hy])
          have hge := cleanExt_r3_not_cln_ge he (Or.inr h.1) hyne0 hyne2 hynp
          have := h.2.2.1; rw [h32, cleanExt_r3_r2 he] at this; omega
        have hbp_sym : IsKBlockingPair G (listRank pref) k μs b a :=
          ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, μs.property]), hbp.2.2.2, hbp.2.2.1⟩
        have hstep_r1 : ∀ r : VarV φ ⊕ ClauseV φ, IsKBlockingPair G (listRank pref) k μs (mkCln 1) (mkCReal r) →
            ∃ μ', KReachable G (listRank pref) k μs μ' ∧ PadsLocked pref he μ' ∧ VacuumReady μ' := fun r hbp' => by
          let μ₁ := blockingMove μs (G.ne_of_adj hbp'.1) hbp'.2.1
          have hl₁ := padsLocked_of_nonpad_step hls (fun _ h => by cases h) (fun _ h => by cases h) hbp'
          have h1_00 : μ₁.val (mkCln 0) = mkCln 0 := by
            have h := blockingMove_apply_old_left μs (G.ne_of_adj hbp'.1) hbp'.2.1 (by rw [h10]; simp [mkCln])
            change μ₁.val (μs.val (mkCln 1)) = μs.val (mkCln 1) at h; rw [h10] at h; exact h
          have h1_23 : μ₁.val (mkCln 2) = mkCln 3 := by
            have hne2 : mkCln 2 ≠ μs.val (mkCReal r) := fun h => by
              have := congrArg μs.val h.symm; rw [μs.property, h23] at this; cases this
            rw [blockingMove_apply_other μs _ _ (by simp [mkCln]) (by simp [mkCln, mkCReal])
              (by rw [h10]; simp [mkCln]) hne2, h23]
          obtain ⟨μ', hr', hl', hv'⟩ := wake_from_r2_r3_not_r0_r1 hk he hl₁ h1_23 (by rw [h1_00]; simp [mkCln])
          exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hls.1 hbp') hr', hl', hv'⟩
        rcases a with i | (p | r)
        · fin_cases i
          · exact absurd hbp (hno_r0 b)
          · rcases b with j | (q | s)
            · fin_cases j
              · exact absurd hbp_sym (hno_r0 _)
              · exact absurd rfl (G.ne_of_adj hbp.1)
              · exact absurd hbp_sym (hno_r2 _)
              · exact absurd hbp_sym (hno_r3 _)
            · exact absurd rfl (hno_pad _ _ hbp_sym q)
            · exact hstep_r1 s hbp
          · exact absurd hbp (hno_r2 b)
          · exact absurd hbp (hno_r3 b)
        · exact absurd rfl (hno_pad _ _ hbp p)
        · rcases b with j | (q | s)
          · fin_cases j
            · exact absurd hbp_sym (hno_r0 _)
            · exact hstep_r1 r hbp_sym
            · exact absurd hbp_sym (hno_r2 _)
            · exact absurd hbp_sym (hno_r3 _)
          · exact absurd rfl (hno_pad _ _ hbp_sym q)
          · let μ₁ := blockingMove μs (G.ne_of_adj hbp.1) hbp.2.1
            have hl₁ := padsLocked_of_nonpad_step hls (fun _ h => by cases h) (fun _ h => by cases h) hbp
            have h1_01 : μ₁.val (mkCln 0) = mkCln 1 := by
              have ha0 : mkCln 0 ≠ μs.val (mkCReal r) := fun h => by
                have := congrArg μs.val h.symm; rw [μs.property, h01] at this; cases this
              have hb0 : mkCln 0 ≠ μs.val (mkCReal s) := fun h => by
                have := congrArg μs.val h.symm; rw [μs.property, h01] at this; cases this
              rw [blockingMove_apply_other μs _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal]) ha0 hb0, h01]
            have h1_23 : μ₁.val (mkCln 2) = mkCln 3 := by
              have ha2 : mkCln 2 ≠ μs.val (mkCReal r) := fun h => by
                have := congrArg μs.val h.symm; rw [μs.property, h23] at this; cases this
              have hb2 : mkCln 2 ≠ μs.val (mkCReal s) := fun h => by
                have := congrArg μs.val h.symm; rw [μs.property, h23] at this; cases this
              rw [blockingMove_apply_other μs _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal]) ha2 hb2, h23]
            have hex_t : ∃ t : VarV φ ⊕ ClauseV φ, μs.val (mkCReal r) = mkCReal t := by
              cases hm : μs.val (mkCReal r) with
              | inl i =>
                exfalso; fin_cases i
                · have h := congrArg μs.val hm; rw [μs.property] at h
                  change mkCReal r = μs.val (mkCln 0) at h; rw [h01] at h; cases h
                · have h := congrArg μs.val hm; rw [μs.property] at h
                  change mkCReal r = μs.val (mkCln 1) at h; rw [h10] at h; cases h
                · have h := congrArg μs.val hm; rw [μs.property] at h
                  change mkCReal r = μs.val (mkCln 2) at h; rw [h23] at h; cases h
                · have h := congrArg μs.val hm; rw [μs.property] at h
                  change mkCReal r = μs.val (mkCln 3) at h; rw [h32] at h; cases h
              | inr v =>
                cases v with
                | inl p => exact absurd hm (padsLocked_nonpad_partner hls (x := mkCReal r) (fun _ h => by cases h) p)
                | inr t => exact ⟨t, rfl⟩
            obtain ⟨t, ht⟩ := hex_t
            have ht_single : μ₁.val (mkCReal t) = mkCReal t := by
              have h := blockingMove_apply_old_left μs (G.ne_of_adj hbp.1) hbp.2.1 (hsingle r)
              change μ₁.val (μs.val (mkCReal r)) = μs.val (mkCReal r) at h; rw [ht] at h; exact h
            obtain ⟨μ', hr', hl', hv'⟩ := wake_from_sleeping_single_real hk he hl₁ h1_01 h1_23 ht_single
            exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hls.1 hbp) hr', hl', hv'⟩
  by_cases h30 : μ.val (mkCln 3) = mkCln 0
  · exact Or.inr (wake_from_r3_r0 hk he hl h30)
  · by_cases h32 : μ.val (mkCln 3) = mkCln 2
    · have h23 : μ.val (mkCln 2) = mkCln 3 := by rw [← h32, μ.property]
      by_cases h01 : μ.val (mkCln 0) = mkCln 1
      · exact hsleep μ hl h01 h23
      · exact Or.inr (wake_from_r2_r3_not_r0_r1 hk he hl h23 h01)
    · have h2ne3 : μ.val (mkCln 2) ≠ mkCln 3 := fun h => h32 (by rw [← h, μ.property])
      have h2np : ∀ p : PadV k, μ.val (mkCln 2) ≠ mkCPad p :=
        padsLocked_nonpad_partner hl (x := mkCln 2) (fun _ h => by cases h)
      have hr2 : k + 1 ≤ listRank pref (mkCln 2) (μ.val (mkCln 2)) := by
        have hge := cleanExt_rank_ge_of_prefix he (x := mkCln 2) (z := μ.val (mkCln 2))
          (l₁ := [mkCln 3] ++ cP0 φ k) (l₂ := [mkCln 0] ++ cP1 φ k ++ [mkCln 1] ++ cP2 φ k)
          (by simp [cleanBasePref, List.append_assoc]) (hl.1 (mkCln 2))
          (by simp [h2ne3, not_mem_cP0 h2np])
        simp only [List.length_append, List.length_cons, List.length_nil, cP0, List.length_map,
          padP0_length φ hk] at hge; omega
      have hr3 : 4 * k + 1 ≤ listRank pref (mkCln 3) (μ.val (mkCln 3)) :=
        cleanExt_r3_not_cln_ge he (hl.1 (mkCln 3)) h30 h32
          (padsLocked_nonpad_partner hl (x := mkCln 3) (fun _ h => by cases h))
      have hbp : IsKBlockingPair G (listRank pref) k μ (mkCln 2) (mkCln 3) :=
        ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]), h2ne3,
          by rw [cleanExt_r2_r3 he]; omega, by rw [cleanExt_r3_r2 he]; omega⟩
      let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
      have hl₁ := padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp
      have h1_23 : μ₁.val (mkCln 2) = mkCln 3 := blockingMove_apply_left μ _ _
      by_cases h01 : μ₁.val (mkCln 0) = mkCln 1
      · rcases hsleep μ₁ hl₁ h01 h1_23 with ⟨μ', hr', hs'⟩ | ⟨μ', hr', hl', hv'⟩
        · exact Or.inl ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hs'⟩
        · exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv'⟩
      · obtain ⟨μ', hr', hl', hv'⟩ := wake_from_r2_r3_not_r0_r1 hk he hl₁ h1_23 h01
        exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv'⟩

private def matchedRealSet {φ : Formula} {k : ℕ} (μ : Matching (CleanV φ k)) :
    Finset (VarV φ ⊕ ClauseV φ) :=
  Finset.univ.filter (fun r => μ.val (mkCReal r) ≠ mkCReal r)

private theorem vacuum_reset {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ)
    (h30 : μ.val (mkCln 3) = mkCln 0) (h11 : μ.val (mkCln 1) = mkCln 1)
    (h22 : μ.val (mkCln 2) = mkCln 2) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' ∧
      (∀ r : VarV φ ⊕ ClauseV φ, μ'.val (mkCReal r) = μ.val (mkCReal r)) := by
  let G := listGraph pref he.irrefl he.symm
  have h03 : μ.val (mkCln 0) = mkCln 3 := by rw [← h30, μ.property]
  -- Step 3: {r₁, r₂}
  have hbp3 : IsKBlockingPair G (listRank pref) k μ (mkCln 1) (mkCln 2) := by
    have hr11 := cleanExt_r1_self_or_r3_ge he (z := mkCln 1) (Or.inl rfl) (Or.inl rfl)
    have hr22 := cleanExt_r2_not_cln_ge he (z := mkCln 2) (Or.inl rfl)
      (by simp [mkCln]) (by simp [mkCln]) (by simp [mkCln]) (fun _ h => by cases h)
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h11]; simp [mkCln],
      by rw [h11, cleanExt_r1_r2 he]; omega,
      by rw [h22, cleanExt_r2_r1 he]; omega⟩
  let μ₃ := blockingMove μ (G.ne_of_adj hbp3.1) hbp3.2.1
  have hl₃ := padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp3
  have h3_12 : μ₃.val (mkCln 1) = mkCln 2 := blockingMove_apply_left μ _ _
  have h3_21 : μ₃.val (mkCln 2) = mkCln 1 := blockingMove_apply_right μ _ _
  have h3_03 : μ₃.val (mkCln 0) = mkCln 3 := by
    rw [blockingMove_apply_other μ _ _ (by simp [mkCln]) (by simp [mkCln])
      (by rw [h11]; simp [mkCln]) (by rw [h22]; simp [mkCln]), h03]
  have h3_real : ∀ r : VarV φ ⊕ ClauseV φ, μ₃.val (mkCReal r) = μ.val (mkCReal r) := fun r =>
    blockingMove_apply_other μ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
      (by rw [h11]; simp [mkCln, mkCReal]) (by rw [h22]; simp [mkCln, mkCReal])
  -- Step 4: {r₀, r₂}
  have hbp4 : IsKBlockingPair G (listRank pref) k μ₃ (mkCln 0) (mkCln 2) :=
    ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h3_03]; simp [mkCln],
      by rw [h3_03, cleanExt_r0_r2 he, cleanExt_r0_r3 he]; omega,
      by rw [h3_21, cleanExt_r2_r0 he, cleanExt_r2_r1 he]; omega⟩
  let μ₄ := blockingMove μ₃ (G.ne_of_adj hbp4.1) hbp4.2.1
  have hl₄ := padsLocked_of_nonpad_step hl₃ (fun _ h => by cases h) (fun _ h => by cases h) hbp4
  have h4_20 : μ₄.val (mkCln 2) = mkCln 0 := blockingMove_apply_right μ₃ _ _
  have h4_33 : μ₄.val (mkCln 3) = mkCln 3 := by
    have h := blockingMove_apply_old_left μ₃ (G.ne_of_adj hbp4.1) hbp4.2.1 (by rw [h3_03]; simp [mkCln])
    change μ₄.val (μ₃.val (mkCln 0)) = μ₃.val (mkCln 0) at h; rw [h3_03] at h; exact h
  have h4_11 : μ₄.val (mkCln 1) = mkCln 1 := by
    have h := blockingMove_apply_old_right μ₃ (G.ne_of_adj hbp4.1) hbp4.2.1 (by rw [h3_21]; simp [mkCln])
    change μ₄.val (μ₃.val (mkCln 2)) = μ₃.val (mkCln 2) at h; rw [h3_21] at h; exact h
  have h4_real : ∀ r : VarV φ ⊕ ClauseV φ, μ₄.val (mkCReal r) = μ₃.val (mkCReal r) := fun r =>
    blockingMove_apply_other μ₃ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
      (by rw [h3_03]; simp [mkCln, mkCReal]) (by rw [h3_21]; simp [mkCln, mkCReal])
  -- Step 5: {r₂, r₃}
  have hbp5 : IsKBlockingPair G (listRank pref) k μ₄ (mkCln 2) (mkCln 3) := by
    have hr33 := cleanExt_r3_not_cln_ge he (z := mkCln 3) (Or.inl rfl)
      (by simp [mkCln]) (by simp [mkCln]) (fun _ h => by cases h)
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h4_20]; simp [mkCln],
      by rw [h4_20, cleanExt_r2_r3 he, cleanExt_r2_r0 he]; omega,
      by rw [h4_33, cleanExt_r3_r2 he]; omega⟩
  let μ₅ := blockingMove μ₄ (G.ne_of_adj hbp5.1) hbp5.2.1
  have hl₅ := padsLocked_of_nonpad_step hl₄ (fun _ h => by cases h) (fun _ h => by cases h) hbp5
  have h5_00 : μ₅.val (mkCln 0) = mkCln 0 := by
    have h := blockingMove_apply_old_left μ₄ (G.ne_of_adj hbp5.1) hbp5.2.1 (by rw [h4_20]; simp [mkCln])
    change μ₅.val (μ₄.val (mkCln 2)) = μ₄.val (mkCln 2) at h; rw [h4_20] at h; exact h
  have h5_11 : μ₅.val (mkCln 1) = mkCln 1 := by
    rw [blockingMove_apply_other μ₄ _ _ (by simp [mkCln]) (by simp [mkCln])
      (by rw [h4_20]; simp [mkCln]) (by rw [h4_33]; simp [mkCln]), h4_11]
  have h5_23 : μ₅.val (mkCln 2) = mkCln 3 := blockingMove_apply_left μ₄ _ _
  have h5_real : ∀ r : VarV φ ⊕ ClauseV φ, μ₅.val (mkCReal r) = μ₄.val (mkCReal r) := fun r =>
    blockingMove_apply_other μ₄ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
      (by rw [h4_20]; simp [mkCln, mkCReal]) (by rw [h4_33]; simp [mkCln, mkCReal])
  refine ⟨μ₅, Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp3)
    (Relation.ReflTransGen.head (kStep_of_bp hl₃.1 hbp4)
      (Relation.ReflTransGen.single (kStep_of_bp hl₄.1 hbp5))),
    hl₅, ⟨h5_00, h5_11, h5_23⟩, fun r => by rw [h5_real, h4_real, h3_real]⟩

private theorem vacuum_step {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ) (hv : VacuumReady μ)
    {rx : VarV φ ⊕ ClauseV φ} (hmatch : μ.val (mkCReal rx) ≠ mkCReal rx) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' ∧
      (matchedRealSet μ').card < (matchedRealSet μ).card := by
  let G := listGraph pref he.irrefl he.symm
  have h32 : μ.val (mkCln 3) = mkCln 2 := by rw [← hv.2.2, μ.property]
  -- Extract real partner ry of rx
  have hex_ry : ∃ ry : VarV φ ⊕ ClauseV φ, μ.val (mkCReal rx) = mkCReal ry := by
    cases hm : μ.val (mkCReal rx) with
    | inl i =>
      exfalso; fin_cases i
      · have h := congrArg μ.val hm; rw [μ.property] at h
        change mkCReal rx = μ.val (mkCln 0) at h; rw [hv.1] at h; cases h
      · have h := congrArg μ.val hm; rw [μ.property] at h
        change mkCReal rx = μ.val (mkCln 1) at h; rw [hv.2.1] at h; cases h
      · have h := congrArg μ.val hm; rw [μ.property] at h
        change mkCReal rx = μ.val (mkCln 2) at h; rw [hv.2.2] at h; cases h
      · have h := congrArg μ.val hm; rw [μ.property] at h
        change mkCReal rx = μ.val (mkCln 3) at h; rw [h32] at h; cases h
    | inr v =>
      cases v with
      | inl p => exact absurd hm (padsLocked_nonpad_partner hl (x := mkCReal rx) (fun _ h => by cases h) p)
      | inr ry => exact ⟨ry, rfl⟩
  obtain ⟨ry, hry⟩ := hex_ry
  have hxy_ne : ry ≠ rx := fun h => hmatch (by rw [hry, h])
  -- Step 1: {r₀, mkCReal rx}
  have hbp1 : IsKBlockingPair G (listRank pref) k μ (mkCln 0) (mkCReal rx) := by
    have hadj : G.Adj (mkCln 0) (mkCReal rx) :=
      cleanExt_mem_of_mem_base he (by
        simp only [cleanBasePref, List.mem_append, cReals, List.mem_map]
        exact Or.inl (Or.inr ⟨Sum.inr rx, (mem_allReals_iff φ k _).mpr (fun _ h => by cases h), rfl⟩))
    have hr0_ub := (cleanExt_r0_real_bounds he rx).2
    have hr0_self := cleanExt_r0_self_ge he
    have hrx_r0 := cleanExt_real_r0 he rx
    have hrx_y := cleanExt_real_nonr0_ge he rx (hl.1 (mkCReal rx))
      (by rw [hry]; simp [mkCln, mkCReal])
      (padsLocked_nonpad_partner hl (x := mkCReal rx) (fun _ h => by cases h))
    refine ⟨hadj, by rw [hv.1]; simp [mkCln, mkCReal],
      by rw [hv.1]; omega, by omega⟩
  let μ₁ := blockingMove μ (G.ne_of_adj hbp1.1) hbp1.2.1
  have hl₁ := padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp1
  have h1_0x : μ₁.val (mkCln 0) = mkCReal rx := blockingMove_apply_left μ _ _
  have h1_11 : μ₁.val (mkCln 1) = mkCln 1 := by
    rw [blockingMove_apply_other μ _ _ (by simp [mkCln]) (by simp [mkCln, mkCReal])
      (by rw [hv.1]; simp [mkCln]) (by rw [hry]; simp [mkCln, mkCReal]), hv.2.1]
  have h1_23 : μ₁.val (mkCln 2) = mkCln 3 := by
    rw [blockingMove_apply_other μ _ _ (by simp [mkCln]) (by simp [mkCln, mkCReal])
      (by rw [hv.1]; simp [mkCln]) (by rw [hry]; simp [mkCln, mkCReal]), hv.2.2]
  have h1_32 : μ₁.val (mkCln 3) = mkCln 2 := by rw [← h1_23, μ₁.property]
  have h1_yy : μ₁.val (mkCReal ry) = mkCReal ry := by
    have h := blockingMove_apply_old_right μ (G.ne_of_adj hbp1.1) hbp1.2.1 hmatch
    change μ₁.val (μ.val (mkCReal rx)) = μ.val (mkCReal rx) at h; rw [hry] at h; exact h
  have h1_other : ∀ r : VarV φ ⊕ ClauseV φ, r ≠ rx → r ≠ ry →
      μ₁.val (mkCReal r) = μ.val (mkCReal r) := fun r hnx hny =>
    blockingMove_apply_other μ _ _ (by simp [mkCln, mkCReal])
      (fun h => hnx (by injection h with h'; injection h'))
      (by rw [hv.1]; simp [mkCln, mkCReal])
      (by rw [hry]; intro h; exact hny (by injection h with h'; injection h'))
  -- Step 2: {r₃, r₀}
  have hbp2 : IsKBlockingPair G (listRank pref) k μ₁ (mkCln 3) (mkCln 0) := by
    have hr0_lb := (cleanExt_r0_real_bounds he rx).1
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [h1_32]; simp [mkCln],
      by rw [h1_32, cleanExt_r3_r0 he, cleanExt_r3_r2 he]; omega,
      by rw [h1_0x, cleanExt_r0_r3 he]; omega⟩
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hbp2.1) hbp2.2.1
  have hl₂ := padsLocked_of_nonpad_step hl₁ (fun _ h => by cases h) (fun _ h => by cases h) hbp2
  have h2_30 : μ₂.val (mkCln 3) = mkCln 0 := blockingMove_apply_left μ₁ _ _
  have h2_11 : μ₂.val (mkCln 1) = mkCln 1 := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp [mkCln]) (by simp [mkCln])
      (by rw [h1_32]; simp [mkCln]) (by rw [h1_0x]; simp [mkCln, mkCReal]), h1_11]
  have h2_22 : μ₂.val (mkCln 2) = mkCln 2 := by
    have h := blockingMove_apply_old_left μ₁ (G.ne_of_adj hbp2.1) hbp2.2.1 (by rw [h1_32]; simp [mkCln])
    change μ₂.val (μ₁.val (mkCln 3)) = μ₁.val (mkCln 3) at h; rw [h1_32] at h; exact h
  have h2_xx : μ₂.val (mkCReal rx) = mkCReal rx := by
    have h := blockingMove_apply_old_right μ₁ (G.ne_of_adj hbp2.1) hbp2.2.1 (by rw [h1_0x]; simp [mkCln, mkCReal])
    change μ₂.val (μ₁.val (mkCln 0)) = μ₁.val (mkCln 0) at h; rw [h1_0x] at h; exact h
  have h2_other : ∀ r : VarV φ ⊕ ClauseV φ, r ≠ rx → μ₂.val (mkCReal r) = μ₁.val (mkCReal r) :=
    fun r hnx => blockingMove_apply_other μ₁ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
      (by rw [h1_32]; simp [mkCln, mkCReal])
      (by rw [h1_0x]; intro h; exact hnx (by injection h with h'; injection h'))
  -- Steps 3–5: reset cleaners without touching any real vertex
  obtain ⟨μ', hr', hl', hv', hreal'⟩ := vacuum_reset hk he hl₂ h2_30 h2_11 h2_22
  have hss : matchedRealSet μ' ⊂ matchedRealSet μ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => ?_, fun heq => ?_⟩
    · simp only [matchedRealSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hreal' r] at hr
      by_cases hrx : r = rx
      · subst hrx; exact absurd h2_xx hr
      · rw [h2_other r hrx] at hr
        by_cases hry' : r = ry
        · subst hry'; exact absurd h1_yy hr
        · rwa [h1_other r hrx hry'] at hr
    · have hmem : rx ∈ matchedRealSet μ := by
        simp [matchedRealSet, hmatch]
      rw [← heq] at hmem
      simp only [matchedRealSet, Finset.mem_filter, Finset.mem_univ, true_and, hreal' rx] at hmem
      exact hmem h2_xx
  exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp1)
    (Relation.ReflTransGen.head (kStep_of_bp hl₁.1 hbp2) hr'),
    hl', hv', Finset.card_lt_card hss⟩

/-- **Stage 3 (Real Vacuum)**: from a pad-locked `VacuumReady` matching, iteratively unmatch
all real vertices via the 5-step cleaner cycle while preserving `PadsLocked ∧ VacuumReady`. -/
theorem stage3_vacuum {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ) (hv : VacuumReady μ) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' ∧
      (∀ r : VarV φ ⊕ ClauseV φ, μ'.val (mkCReal r) = mkCReal r) := by
  suffices h : ∀ (n : ℕ) (μ : Matching (CleanV φ k)), (matchedRealSet μ).card ≤ n →
      PadsLocked pref he μ → VacuumReady μ →
      ∃ μ' : Matching (CleanV φ k),
        KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
        PadsLocked pref he μ' ∧ VacuumReady μ' ∧
        (∀ r : VarV φ ⊕ ClauseV φ, μ'.val (mkCReal r) = mkCReal r) from
    h (matchedRealSet μ).card μ (le_refl _) hl hv
  intro n
  induction n with
  | zero =>
    intro μ hle hl hv
    refine ⟨μ, Relation.ReflTransGen.refl, hl, hv, fun r => ?_⟩
    by_contra hne
    have hmem : r ∈ matchedRealSet μ := by simp [matchedRealSet, hne]
    have hpos : 0 < (matchedRealSet μ).card := Finset.card_pos.mpr ⟨r, hmem⟩
    omega
  | succ m ih =>
    intro μ hle hl hv
    by_cases hall : ∀ r : VarV φ ⊕ ClauseV φ, μ.val (mkCReal r) = mkCReal r
    · exact ⟨μ, Relation.ReflTransGen.refl, hl, hv, hall⟩
    · push_neg at hall
      obtain ⟨rx, hrx⟩ := hall
      obtain ⟨μ₁, hr₁, hl₁, hv₁, hlt⟩ := vacuum_step hk he hl hv hrx
      obtain ⟨μ', hr', hl', hv', hall'⟩ := ih μ₁ (by omega) hl₁ hv₁
      exact ⟨μ', Relation.ReflTransGen.trans hr₁ hr', hl', hv', hall'⟩

private theorem cleanExt_real_core_rank_le {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ hk pref)
    (r s : VarV φ ⊕ ClauseV φ) (hmem : (Sum.inr s : V φ k) ∈ realCorePref φ k r) :
    listRank pref (mkCReal r) (mkCReal s) ≤ (realCorePref φ k r).length + k := by
  rw [cleanExt_real_core_rank he r s hmem]
  have hm2 : (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r) := by
    rw [basePref_real_eq]; exact List.mem_append_left _ hmem
  have hr2 : (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) =
      posOf (realCorePref φ k r) (Sum.inr s) + 1 := by
    simp only [profileInc, listProfile_rank]
    rw [listRank_of_mem _ (not_mem_basePref_self φ hk) hm2]
    change posOf (basePref φ hk (Sum.inr r)) (Sum.inr s) + 1 = _
    rw [basePref_real_eq, posOf_append_left hmem]
  have hlt := posOf_lt_length_of_mem hmem
  rw [hr2]; omega

private theorem realCorePref_symm {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {r s : VarV φ ⊕ ClauseV φ} (hmem : (Sum.inr s : V φ k) ∈ realCorePref φ k r) :
    (Sum.inr r : V φ k) ∈ realCorePref φ k s := by
  have h1 : (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r) := by
    rw [basePref_real_eq]; exact List.mem_append_left _ hmem
  have h2 : (Sum.inr r : V φ k) ∈ basePref φ hk (Sum.inr s) := mem_basePref_symm φ hk h1
  rw [basePref_real_eq, List.mem_append] at h2
  rcases h2 with hcore | hpad
  · exact hcore
  · exfalso; obtain ⟨p, hp⟩ := mem_padP2_isPad hpad; cases hp

private theorem core_real_partners {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μc : Matching (V φ k)}
    (hμc : IsKStable (graphInc φ (by omega)) (profileInc φ (by omega)).rank k μc)
    (r : VarV φ ⊕ ClauseV φ) :
    ∃ s : VarV φ ⊕ ClauseV φ, s ≠ r ∧ μc.val (Sum.inr r) = Sum.inr s ∧
      (Sum.inr s : V φ k) ∈ realCorePref φ k r := by
  have hk1 : 1 ≤ k := by omega
  have hv := validRank_profileInc φ hk1
  have hne_self : μc.val (Sum.inr r) ≠ Sum.inr r := by
    rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · rcases lemma_var_rigidity hk1 hv hμc v with hT | hF
      · cases b
        · have h := hT i
          have h' : μc.val (mkV v i) = mkU v i := by rw [← h, μc.property]
          change μc.val (mkV v i) ≠ mkV v i; rw [h']; intro heq; cases heq
        · change μc.val (mkU v i) ≠ mkU v i; rw [hT i]; intro heq; cases heq
      · cases b
        · change μc.val (mkV v i) ≠ mkV v i; rw [hF i]; intro heq; simp [mkU, mkV] at heq
        · have h := hF (cycPrev (two_le_varLen φ v) i)
          rw [cycNext_cycPrev] at h
          have h' : μc.val (mkU v i) = mkV v (cycPrev (two_le_varLen φ v) i) := by
            rw [← h, μc.property]
          change μc.val (mkU v i) ≠ mkU v i; rw [h']; intro heq; simp [mkU, mkV] at heq
    · obtain ⟨j₀, hd, hbc, hww⟩ := lemma_clause_rigidity hk1 hv hμc c
      cases nd with
      | d => change μc.val (mkClause c .d) ≠ mkClause c .d; rw [hd]; intro heq; cases heq
      | b => change μc.val (mkClause c .b) ≠ mkClause c .b; rw [hbc]; intro heq; cases heq
      | c =>
        have hcb : μc.val (mkClause c .c) = mkClause c .b := by rw [← hbc, μc.property]
        change μc.val (mkClause c .c) ≠ mkClause c .c; rw [hcb]; intro heq; cases heq
      | w j =>
        have hw0 : μc.val (mkClause c (.w j₀)) = mkClause c .d := by rw [← hd, μc.property]
        have hw2 : μc.val (mkClause c (.w (j₀ + 2))) = mkClause c (.w (j₀ + 1)) := by
          rw [← hww, μc.property]
        have hexh : j = j₀ ∨ j = j₀ + 1 ∨ j = j₀ + 2 := by
          fin_cases j₀ <;> fin_cases j <;> decide
        change μc.val (mkClause c (.w j)) ≠ mkClause c (.w j)
        rcases hexh with rfl | rfl | rfl
        · rw [hw0]; intro heq; cases heq
        · rw [hww]; intro heq; fin_cases j₀ <;> simp [mkClause] at heq
        · rw [hw2]; intro heq; fin_cases j₀ <;> simp [mkClause] at heq
  have hadj : (graphInc φ hk1).Adj (Sum.inr r) (μc.val (Sum.inr r)) :=
    (hμc.1 (Sum.inr r)).resolve_left hne_self
  have hnp : ∀ p : PadV k, μc.val (Sum.inr r) ≠ mkPad p :=
    real_not_matched_pad hk1 hv hμc (fun _ h => by cases h)
  cases hm : μc.val (Sum.inr r) with
  | inl p => exact absurd hm (hnp p)
  | inr s =>
    have hmem_bp : (Sum.inr s : V φ k) ∈ basePref φ hk1 (Sum.inr r) := by
      rw [← hm]; exact hadj
    rw [basePref_real_eq, List.mem_append] at hmem_bp
    have hcore : (Sum.inr s : V φ k) ∈ realCorePref φ k r := by
      rcases hmem_bp with hc | hp
      · exact hc
      · exfalso; obtain ⟨p, hp'⟩ := mem_padP2_isPad hp; cases hp'
    exact ⟨s, fun h => hne_self (by rw [hm, h]), rfl, hcore⟩

private def singleRealSet {φ : Formula} {k : ℕ} (μ : Matching (CleanV φ k)) :
    Finset (VarV φ ⊕ ClauseV φ) :=
  Finset.univ.filter (fun r => μ.val (mkCReal r) = mkCReal r)

private theorem rebuild_reals {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ (by omega) pref)
    {μc : Matching (V φ k)}
    (hμc : IsKStable (graphInc φ (by omega)) (profileInc φ (by omega)).rank k μc)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ) (hv : VacuumReady μ)
    (hinv : ∀ r : VarV φ ⊕ ClauseV φ,
      μ.val (mkCReal r) = mkCReal r ∨ μ.val (mkCReal r) = mkCV (μc.val (Sum.inr r))) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      PadsLocked pref he μ' ∧ VacuumReady μ' ∧
      (∀ r : VarV φ ⊕ ClauseV φ, μ'.val (mkCReal r) = mkCV (μc.val (Sum.inr r))) := by
  let G := listGraph pref he.irrefl he.symm
  suffices h : ∀ (n : ℕ) (μ : Matching (CleanV φ k)), (singleRealSet μ).card ≤ n →
      PadsLocked pref he μ → VacuumReady μ →
      (∀ r : VarV φ ⊕ ClauseV φ,
        μ.val (mkCReal r) = mkCReal r ∨ μ.val (mkCReal r) = mkCV (μc.val (Sum.inr r))) →
      ∃ μ' : Matching (CleanV φ k),
        KReachable G (listRank pref) k μ μ' ∧
        PadsLocked pref he μ' ∧ VacuumReady μ' ∧
        (∀ r : VarV φ ⊕ ClauseV φ, μ'.val (mkCReal r) = mkCV (μc.val (Sum.inr r))) from
    h (singleRealSet μ).card μ (le_refl _) hl hv hinv
  intro n
  induction n with
  | zero =>
    intro μ hle hl hv hinv
    refine ⟨μ, Relation.ReflTransGen.refl, hl, hv, fun r => ?_⟩
    rcases hinv r with hsing | hdone
    · exfalso
      have hpos : 0 < (singleRealSet μ).card :=
        Finset.card_pos.mpr ⟨r, by simp [singleRealSet, hsing]⟩
      omega
    · exact hdone
  | succ m ih =>
    intro μ hle hl hv hinv
    by_cases hnone : ∀ r : VarV φ ⊕ ClauseV φ, μ.val (mkCReal r) ≠ mkCReal r
    · exact ⟨μ, Relation.ReflTransGen.refl, hl, hv, fun r => (hinv r).resolve_left (hnone r)⟩
    · push_neg at hnone
      obtain ⟨r, hr_sing⟩ := hnone
      obtain ⟨s, hsr, hcs, hmem_rs⟩ := core_real_partners hk hμc r
      have hcr : μc.val (Sum.inr s) = Sum.inr r := by rw [← hcs, μc.property]
      have hmem_sr : (Sum.inr r : V φ k) ∈ realCorePref φ k s := realCorePref_symm (by omega) hmem_rs
      have hs_sing : μ.val (mkCReal s) = mkCReal s := by
        rcases hinv s with hs | hs
        · exact hs
        · exfalso; rw [hcr] at hs
          have h1 := congrArg μ.val hs; rw [μ.property, hr_sing] at h1
          exact hsr (by injection h1 with h'; injection h')
      have hbp : IsKBlockingPair G (listRank pref) k μ (mkCReal r) (mkCReal s) := by
        have hadj : G.Adj (mkCReal r) (mkCReal s) :=
          cleanExt_mem_of_mem_base he (by
            simp only [cleanBasePref, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inr ⟨Sum.inr s, hmem_rs, rfl⟩)))
        have h1 := cleanExt_real_core_rank_le he r s hmem_rs
        have h2 := cleanExt_real_self_ge he r
        have h3 := cleanExt_real_core_rank_le he s r hmem_sr
        have h4 := cleanExt_real_self_ge he s
        refine ⟨hadj, by rw [hr_sing]; intro h; exact hsr (by injection h with h'; injection h' : r = s).symm,
          by rw [hr_sing]; omega, by rw [hs_sing]; omega⟩
      let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
      have hl₁ := padsLocked_of_nonpad_step hl (fun _ h => by cases h) (fun _ h => by cases h) hbp
      have hv₁ : VacuumReady μ₁ := by
        refine ⟨?_, ?_, ?_⟩
        · rw [blockingMove_apply_other μ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
            (by rw [hr_sing]; simp [mkCln, mkCReal]) (by rw [hs_sing]; simp [mkCln, mkCReal]), hv.1]
        · rw [blockingMove_apply_other μ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
            (by rw [hr_sing]; simp [mkCln, mkCReal]) (by rw [hs_sing]; simp [mkCln, mkCReal]), hv.2.1]
        · rw [blockingMove_apply_other μ _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
            (by rw [hr_sing]; simp [mkCln, mkCReal]) (by rw [hs_sing]; simp [mkCln, mkCReal]), hv.2.2]
      have h1_r : μ₁.val (mkCReal r) = mkCReal s := blockingMove_apply_left μ _ _
      have h1_s : μ₁.val (mkCReal s) = mkCReal r := blockingMove_apply_right μ _ _
      have h1_other : ∀ t : VarV φ ⊕ ClauseV φ, t ≠ r → t ≠ s →
          μ₁.val (mkCReal t) = μ.val (mkCReal t) := fun t htr hts =>
        blockingMove_apply_other μ _ _
          (fun h => htr (by injection h with h'; injection h'))
          (fun h => hts (by injection h with h'; injection h'))
          (by rw [hr_sing]; intro h; exact htr (by injection h with h'; injection h'))
          (by rw [hs_sing]; intro h; exact hts (by injection h with h'; injection h'))
      have hinv₁ : ∀ t : VarV φ ⊕ ClauseV φ,
          μ₁.val (mkCReal t) = mkCReal t ∨ μ₁.val (mkCReal t) = mkCV (μc.val (Sum.inr t)) := by
        intro t
        by_cases htr : t = r
        · subst htr; right; rw [h1_r, hcs]
        · by_cases hts : t = s
          · subst hts; right; rw [h1_s, hcr]
          · rw [h1_other t htr hts]; exact hinv t
      have hss : singleRealSet μ₁ ⊂ singleRealSet μ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun t ht => ?_, fun heq => ?_⟩
        · simp only [singleRealSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          by_cases htr : t = r
          · subst htr; rw [h1_r] at ht; exact absurd (by injection ht with h'; injection h') hsr
          · by_cases hts : t = s
            · subst hts; rw [h1_s] at ht; exact absurd (by injection ht with h'; injection h' : r = t).symm hsr
            · rwa [h1_other t htr hts] at ht
        · have hmem : r ∈ singleRealSet μ := by simp [singleRealSet, hr_sing]
          rw [← heq] at hmem
          simp only [singleRealSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [h1_r] at hmem
          exact hsr (by injection hmem with h'; injection h')
      have hlt := Finset.card_lt_card hss
      obtain ⟨μ', hr', hl', hv', hdone'⟩ := ih μ₁ (by omega) hl₁ hv₁ hinv₁
      exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hv', hdone'⟩

/-- **Stage 4 (Rebuild & Lock)**: from a pad-locked, vacuum-ready matching with all real vertices
single, and given `φ.Satisfiable` (`k ≥ 2`), rebuild the `k`-stable real matching edge-by-edge,
close `{r₀, r₁}`, and prove the resulting matching is `k`-stable on `CleanV φ k`. -/
theorem stage4_rebuild {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ (by omega) pref)
    (hsat : φ.Satisfiable)
    {μ : Matching (CleanV φ k)} (hl : PadsLocked pref he μ) (hv : VacuumReady μ)
    (hsingle : ∀ r : VarV φ ⊕ ClauseV φ, μ.val (mkCReal r) = mkCReal r) :
    ∃ μ' : Matching (CleanV φ k),
      KReachable (listGraph pref he.irrefl he.symm) (listRank pref) k μ μ' ∧
      IsKStable (listGraph pref he.irrefl he.symm) (listRank pref) k μ' := by
  let G := listGraph pref he.irrefl he.symm
  have hk1 : 1 ≤ k := by omega
  obtain ⟨μc, hμc⟩ := validRank_complete hk (validRank_profileInc φ hk1) hsat
  obtain ⟨μr, hrr, hlr, hvr, hrealr⟩ := rebuild_reals hk he hμc hl hv (fun r => Or.inl (hsingle r))
  -- Final step: {r₀, r₁}
  have hbp01 : IsKBlockingPair G (listRank pref) k μr (mkCln 0) (mkCln 1) := by
    have hr0_self := cleanExt_r0_self_ge he
    have hr1_self := cleanExt_r1_self_or_r3_ge he (z := mkCln 1) (Or.inl rfl) (Or.inl rfl)
    refine ⟨cleanExt_mem_of_mem_base he (by simp [cleanBasePref]),
      by rw [hvr.1]; simp [mkCln],
      by rw [hvr.1, cleanExt_r0_r1 he]; omega,
      by rw [hvr.2.1, cleanExt_r1_r0 he]; omega⟩
  let μf := blockingMove μr (G.ne_of_adj hbp01.1) hbp01.2.1
  have hlf := padsLocked_of_nonpad_step hlr (fun _ h => by cases h) (fun _ h => by cases h) hbp01
  have hf_01 : μf.val (mkCln 0) = mkCln 1 := blockingMove_apply_left μr _ _
  have hf_10 : μf.val (mkCln 1) = mkCln 0 := blockingMove_apply_right μr _ _
  have hf_23 : μf.val (mkCln 2) = mkCln 3 := by
    rw [blockingMove_apply_other μr _ _ (by simp [mkCln]) (by simp [mkCln])
      (by rw [hvr.1]; simp [mkCln]) (by rw [hvr.2.1]; simp [mkCln]), hvr.2.2]
  have hf_32 : μf.val (mkCln 3) = mkCln 2 := by rw [← hf_23, μf.property]
  have hf_real : ∀ r : VarV φ ⊕ ClauseV φ, μf.val (mkCReal r) = mkCV (μc.val (Sum.inr r)) := fun r => by
    rw [blockingMove_apply_other μr _ _ (by simp [mkCln, mkCReal]) (by simp [mkCln, mkCReal])
      (by rw [hvr.1]; simp [mkCln, mkCReal]) (by rw [hvr.2.1]; simp [mkCln, mkCReal]), hrealr r]
  refine ⟨μf, Relation.ReflTransGen.tail hrr (kStep_of_bp hlr.1 hbp01), hlf.1, ?_⟩
  -- Prove no k-blocking pair in μf
  have hno_pad : ∀ x y, IsKBlockingPair G (listRank pref) k μf x y → ∀ p : PadV k, x ≠ mkCPad p := by
    intro x y hxy p hx; subst hx
    rcases y with i | (q | r)
    · exact padsLocked_no_pad_nonpad_bp hk1 hlf p (fun _ h => by cases h) hxy
    · exact hlf.2.2 p q hxy
    · exact padsLocked_no_pad_nonpad_bp hk1 hlf p (fun _ h => by cases h) hxy
  have hno_r0 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μf (mkCln 0) y := fun y h => by
    have hpos := cleanExt_rank_pos he h.1
    have := h.2.2.1; rw [hf_01, cleanExt_r0_r1 he] at this; omega
  have hno_r2 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μf (mkCln 2) y := fun y h => by
    have hpos := cleanExt_rank_pos he h.1
    have := h.2.2.1; rw [hf_23, cleanExt_r2_r3 he] at this; omega
  have hno_r3 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μf (mkCln 3) y := fun y h => by
    have hsym : IsKBlockingPair G (listRank pref) k μf y (mkCln 3) :=
      ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μf.property]), h.2.2.2, h.2.2.1⟩
    have hynp : ∀ p : PadV k, y ≠ mkCPad p := hno_pad y (mkCln 3) hsym
    have hyne0 : y ≠ mkCln 0 := fun hy => by subst hy; exact hno_r0 (mkCln 3) hsym
    have hyne2 : y ≠ mkCln 2 := fun hy => h.2.1 (by rw [hf_32, hy])
    have hge := cleanExt_r3_not_cln_ge he (Or.inr h.1) hyne0 hyne2 hynp
    have := h.2.2.1; rw [hf_32, cleanExt_r3_r2 he] at this; omega
  have hno_r1 : ∀ y, ¬ IsKBlockingPair G (listRank pref) k μf (mkCln 1) y := fun y h => by
    have hsym : IsKBlockingPair G (listRank pref) k μf y (mkCln 1) :=
      ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μf.property]), h.2.2.2, h.2.2.1⟩
    rcases y with j | (q | r)
    · fin_cases j
      · exact hno_r0 (mkCln 1) hsym
      · exact G.ne_of_adj h.1 rfl
      · exact hno_r2 (mkCln 1) hsym
      · have hge := cleanExt_r1_self_or_r3_ge he (Or.inr h.1) (Or.inr rfl)
        have := h.2.2.1; rw [hf_10, cleanExt_r1_r0 he] at this; omega
    · exact hno_pad _ _ hsym q rfl
    · obtain ⟨s, _, hcs, hmem_rs⟩ := core_real_partners hk hμc r
      have hr_core := cleanExt_real_core_rank_le he r s hmem_rs
      have hr_r1 := cleanExt_real_r1 he r
      have h2 := h.2.2.2; rw [hf_real r, hcs] at h2
      change listRank pref (mkCReal r) (mkCln 1) + k ≤ listRank pref (mkCReal r) (mkCReal s) at h2
      omega
  intro a b hbp
  have hsym : IsKBlockingPair G (listRank pref) k μf b a :=
    ⟨hbp.1.symm, fun heq => hbp.2.1 (by rw [← heq, μf.property]), hbp.2.2.2, hbp.2.2.1⟩
  rcases a with i | (p | r)
  · fin_cases i
    · exact hno_r0 b hbp
    · exact hno_r1 b hbp
    · exact hno_r2 b hbp
    · exact hno_r3 b hbp
  · exact hno_pad _ _ hbp p rfl
  · rcases b with j | (q | s)
    · fin_cases j
      · exact hno_r0 _ hsym
      · exact hno_r1 _ hsym
      · exact hno_r2 _ hsym
      · exact hno_r3 _ hsym
    · exact hno_pad _ _ hsym q rfl
    · obtain ⟨r', _, hcr', hmem_rr'⟩ := core_real_partners hk hμc r
      obtain ⟨s', _, hcs', hmem_ss'⟩ := core_real_partners hk hμc s
      by_cases hmem_rs : (Sum.inr s : V φ k) ∈ realCorePref φ k r
      · have hmem_sr : (Sum.inr r : V φ k) ∈ realCorePref φ k s := realCorePref_symm hk1 hmem_rs
        have hadj_c : (graphInc φ hk1).Adj (Sum.inr r) (Sum.inr s) := by
          change (Sum.inr s : V φ k) ∈ basePref φ hk1 (Sum.inr r)
          rw [basePref_real_eq]; exact List.mem_append_left _ hmem_rs
        have hne_c : μc.val (Sum.inr r) ≠ Sum.inr s := fun heq =>
          hbp.2.1 (by rw [hf_real r, heq])
        have h1 := hbp.2.2.1
        rw [hf_real r, hcr'] at h1
        change listRank pref (mkCReal r) (mkCReal s) + k ≤ listRank pref (mkCReal r) (mkCReal r') at h1
        rw [cleanExt_real_core_rank he r s hmem_rs, cleanExt_real_core_rank he r r' hmem_rr'] at h1
        have h2 := hbp.2.2.2
        rw [hf_real s, hcs'] at h2
        change listRank pref (mkCReal s) (mkCReal r) + k ≤ listRank pref (mkCReal s) (mkCReal s') at h2
        rw [cleanExt_real_core_rank he s r hmem_sr, cleanExt_real_core_rank he s s' hmem_ss'] at h2
        exact hμc.2 (Sum.inr r) (Sum.inr s)
          ⟨hadj_c, hne_c, by rw [hcr']; omega, by rw [hcs']; omega⟩
      · have hge := cleanExt_real_noncore_rank_ge he r s (Or.inr hbp.1) hmem_rs
        have hle := cleanExt_real_core_rank_le he r r' hmem_rr'
        have h1 := hbp.2.2.1; rw [hf_real r, hcr'] at h1
        change listRank pref (mkCReal r) (mkCReal s) + k ≤ listRank pref (mkCReal r) (mkCReal r') at h1
        omega

end CleanCompleteness

/-! ## Section 5: Main Theorems (Weak `k`-Convergence from Every Start, Incomplete & Complete) -/
section MainTheorems

open Roommates.Complexity

/-- Unified weak `k`-convergence from every acceptable matching for any `CleanExt` profile when
`φ` is satisfiable (`k ≥ 2`). Combines Stages 1–4. -/
theorem cleanExt_weakConverges_of_sat {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {pref : CleanV φ k → List (CleanV φ k)} (he : CleanExt φ (by omega) pref)
    (hsat : φ.Satisfiable) :
    WeakConverges (listGraph pref he.irrefl he.symm) (listRank pref) k := by
  have hk1 : 1 ≤ k := by omega
  intro μ₀ hacc₀
  obtain ⟨μ₁, hr₁, hl₁⟩ := stage1_pads hk1 he μ₀ hacc₀
  rcases stage2_wake hk1 he hl₁ with ⟨μ₂, hr₂, hs₂⟩ | ⟨μ₂, hr₂, hl₂, hv₂⟩
  · exact ⟨μ₂, hr₁.trans hr₂, hs₂⟩
  · obtain ⟨μ₃, hr₃, hl₃, hv₃, hsing₃⟩ := stage3_vacuum hk1 he hl₂ hv₂
    obtain ⟨μ₄, hr₄, hs₄⟩ := stage4_rebuild hk he hsat hl₃ hv₃ hsing₃
    exact ⟨μ₄, ((hr₁.trans hr₂).trans hr₃).trans hr₄, hs₄⟩

private theorem emptyMatching_isAcceptable {α : Type*} [DecidableEq α] (G : SimpleGraph α) :
    IsAcceptable G (emptyMatching α) := fun _ => Or.inl rfl

/-- **Incomplete Lists (`cleanProfileInc`, every acceptable start, `k ≥ 2`)**: for every 3-SAT
formula `φ` and every `k ≥ 2`, `cleanProfileInc φ _` on `4n + 12m + 4k + 2` agents satisfies
`WeakConverges` if and only if `φ` is satisfiable (NP-hardness follows for each fixed `k ≥ 2`). -/
theorem weakConverges_cleanInc_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro hw
    obtain ⟨μ', _, hs'⟩ := hw (emptyMatching _) (emptyMatching_isAcceptable _)
    exact cleanInc_isKStable_sound hk1 hs'
  · intro hsat
    exact cleanExt_weakConverges_of_sat hk (cleanExt_base φ hk1) hsat

/-- **Complete Lists (`cleanProfileComp` on `⊤`, every start, `k ≥ 2`)**: for every 3-SAT
formula `φ` and every `k ≥ 2`, `cleanProfileComp φ _` on `CleanV φ k` (`4n + 12m + 4k + 2` agents)
satisfies `WeakConverges` if and only if `φ` is satisfiable (NP-hardness follows for each fixed `k ≥ 2`). -/
theorem weakConverges_cleanComp_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (CleanV φ k)) (cleanProfileComp φ (by omega)).rank k ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro hw
    obtain ⟨μ', _, hs'⟩ := hw (emptyMatching _) (emptyMatching_isAcceptable _)
    exact cleanComp_isKStable_sound hk1 hs'
  · intro hsat
    have he := cleanExt_comp φ hk1
    have hG : listGraph (cleanPrefComp φ hk1) he.irrefl he.symm = ⊤ := by
      ext x y; simp only [listGraph, SimpleGraph.top_adj]
      exact ⟨fun h heq => he.irrefl x (heq ▸ h), fun h => mem_cleanPrefComp_of_ne φ hk1 x y (Ne.symm h)⟩
    have hw := cleanExt_weakConverges_of_sat hk he hsat
    rw [hG] at hw
    exact hw

/-! ### Transporting `WeakConverges ⊤` along an equivalence `β ≃ α` -/

private def conjMatching {α β : Type*} (e : β ≃ α) (μ : Matching α) : Matching β :=
  ⟨e.trans (μ.val.trans e.symm), fun x => by
    simp only [Equiv.trans_apply]
    rw [e.apply_symm_apply, μ.property, e.symm_apply_apply]⟩

private theorem conjMatching_symm_conj {α β : Type*} (e : β ≃ α) (μ : Matching β) :
    conjMatching e (conjMatching e.symm μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp [conjMatching]

private theorem conjMatching_conj_symm {α β : Type*} (e : β ≃ α) (μ : Matching α) :
    conjMatching e.symm (conjMatching e μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp [conjMatching]

private theorem isAcceptable_top {α : Type*} (μ : Matching α) :
    IsAcceptable (⊤ : SimpleGraph α) μ := fun x => by
  by_cases h : μ.val x = x
  · exact Or.inl h
  · exact Or.inr (Ne.symm h)

private theorem conjMatching_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    conjMatching e (blockingMove μ hij hneq) =
      blockingMove (conjMatching e μ) (fun h => hij (e.symm.injective h))
        (fun h => hneq (by
          have h' : e.symm (μ.val i) = e.symm j := by simpa [conjMatching] using h
          exact e.symm.injective h')) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change e.symm (blockingMoveFun μ i j (e x)) =
    blockingMoveFun (conjMatching e μ) (e.symm i) (e.symm j) x
  unfold blockingMoveFun
  simp only [conjMatching, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  split_ifs <;> simp_all

private theorem kBlockingStep_top_conj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) {rankA : α → α → ℕ} {rankB : β → β → ℕ}
    (hrank : ∀ x y, rankB x y = rankA (e x) (e y)) {k : ℕ}
    {μ₁ μ₂ : Matching α} (hstep : KBlockingStep ⊤ rankA k μ₁ μ₂) :
    KBlockingStep ⊤ rankB k (conjMatching e μ₁) (conjMatching e μ₂) := by
  obtain ⟨_, i, j, hbp, hμ₂⟩ := hstep
  refine ⟨isAcceptable_top _, e.symm i, e.symm j, ?_, ?_⟩
  · refine ⟨fun h => hbp.1 (e.symm.injective h), ?_, ?_, ?_⟩
    · intro h
      have h' : e.symm (μ₁.val i) = e.symm j := by simpa [conjMatching] using h
      exact hbp.2.1 (e.symm.injective h')
    · simp only [conjMatching, Equiv.trans_apply, hrank, e.apply_symm_apply]
      exact hbp.2.2.1
    · simp only [conjMatching, Equiv.trans_apply, hrank, e.apply_symm_apply]
      exact hbp.2.2.2
  · rw [hμ₂, conjMatching_blockingMove]

private theorem kReachable_top_conj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) {rankA : α → α → ℕ} {rankB : β → β → ℕ}
    (hrank : ∀ x y, rankB x y = rankA (e x) (e y)) {k : ℕ}
    {μ₁ μ₂ : Matching α} (hreach : KReachable ⊤ rankA k μ₁ μ₂) :
    KReachable ⊤ rankB k (conjMatching e μ₁) (conjMatching e μ₂) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (kBlockingStep_top_conj e hrank hstep)

private theorem isKStable_top_conj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) {rankA : α → α → ℕ} {rankB : β → β → ℕ}
    (hrank : ∀ x y, rankB x y = rankA (e x) (e y)) {k : ℕ}
    {μ : Matching α} (hstab : IsKStable ⊤ rankA k μ) :
    IsKStable ⊤ rankB k (conjMatching e μ) := by
  refine ⟨isAcceptable_top _, fun x y hbp => hstab.2 (e x) (e y) ?_⟩
  refine ⟨fun h => hbp.1 (e.injective h), ?_, ?_, ?_⟩
  · intro h; apply hbp.2.1
    show e.symm (μ.val (e x)) = y
    rw [h, e.symm_apply_apply]
  · have h1 := hbp.2.2.1
    simp only [conjMatching, Equiv.trans_apply, hrank, e.apply_symm_apply] at h1
    exact h1
  · have h2 := hbp.2.2.2
    simp only [conjMatching, Equiv.trans_apply, hrank, e.apply_symm_apply] at h2
    exact h2

theorem weakConverges_top_equiv_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) {rankA : α → α → ℕ} {rankB : β → β → ℕ}
    (hrank : ∀ x y, rankB x y = rankA (e x) (e y)) (k : ℕ) :
    WeakConverges ⊤ rankB k ↔ WeakConverges ⊤ rankA k := by
  have hrank_symm : ∀ x y, rankA x y = rankB (e.symm x) (e.symm y) := fun x y => by
    rw [hrank, e.apply_symm_apply, e.apply_symm_apply]
  constructor
  · intro hwB μ _
    obtain ⟨μ', hr', hs'⟩ := hwB (conjMatching e μ) (isAcceptable_top _)
    have hr := kReachable_top_conj e.symm hrank_symm hr'
    rw [conjMatching_conj_symm] at hr
    exact ⟨conjMatching e.symm μ', hr, isKStable_top_conj e.symm hrank_symm hs'⟩
  · intro hwA μ _
    obtain ⟨μ', hr', hs'⟩ := hwA (conjMatching e.symm μ) (isAcceptable_top _)
    have hr := kReachable_top_conj e hrank hr'
    rw [conjMatching_symm_conj] at hr
    exact ⟨conjMatching e μ', hr, isKStable_top_conj e hrank hs'⟩

/-- **Complete Lists (`RoommatesEven.Upstream.CompleteProfile`, every start, `k ≥ 2`)**: for
every 3-SAT formula `φ` and every `k ≥ 2`, `cleanCompleteProfile φ _` on `4n + 12m + 4k + 2`
agents (`card_CleanV_eq`) satisfies `WeakConverges` if and only if `φ` is satisfiable
(NP-hardness follows for each fixed `k ≥ 2`). -/
theorem weakConverges_cleanCompleteProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ k))))
      (cleanCompleteProfile φ (by omega)).partnerRank k ↔ φ.Satisfiable := by
  have hk1 : 1 ≤ k := by omega
  rw [cleanCompleteProfile,
    weakConverges_top_equiv_iff (Fintype.equivFin (CleanV φ k)).symm
      (graphProfileTopToComplete_partnerRank (cleanProfileComp φ hk1)
        (Fintype.equivFin (CleanV φ k)).symm) k]
  exact weakConverges_cleanComp_iff φ hk

/-- **Specialization to `k = 2` (Incomplete Lists, Every Start)**. -/
theorem weakConverges_cleanInc_2_iff (φ : Formula) :
    WeakConverges (cleanGraphInc φ (k := 2) (by omega)) (cleanProfileInc φ (k := 2) (by omega)).rank 2 ↔
      φ.Satisfiable :=
  weakConverges_cleanInc_iff φ (by omega)

/-- **Specialization to `k = 2` (Complete Lists `CompleteProfile`, Every Start)**. -/
theorem weakConverges_cleanCompleteProfile_2_iff (φ : Formula) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ 2))))
      (cleanCompleteProfile φ (by omega)).partnerRank 2 ↔ φ.Satisfiable :=
  weakConverges_cleanCompleteProfile_iff φ (by omega)

/-- Explicit equivalence between all three properties (`WeakConverges`, `WeakConvergesFromEmpty`,
and existence of a `k`-stable matching) on `cleanProfileInc φ _` for `k ≥ 2`. -/
theorem cleanInc_all_equiv (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (WeakConverges (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable) ∧
    (WeakConvergesFromEmpty (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable) ∧
    ((∃ μ : Matching (CleanV φ k),
        IsKStable (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k μ) ↔
      φ.Satisfiable) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨weakConverges_cleanInc_iff φ hk, ?_, ?_⟩
  · constructor
    · rintro ⟨μ', _, hs'⟩; exact cleanInc_isKStable_sound hk1 hs'
    · intro hsat
      exact (weakConverges_cleanInc_iff φ hk).mpr hsat (emptyMatching _) (emptyMatching_isAcceptable _)
  · constructor
    · rintro ⟨μ', hs'⟩; exact cleanInc_isKStable_sound hk1 hs'
    · intro hsat
      obtain ⟨μ', _, hs'⟩ :=
        (weakConverges_cleanInc_iff φ hk).mpr hsat (emptyMatching _) (emptyMatching_isAcceptable _)
      exact ⟨μ', hs'⟩

/-- Explicit equivalence between all three properties on `cleanCompleteProfile φ _` for `k ≥ 2`. -/
theorem cleanCompleteProfile_all_equiv (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ k))))
      (cleanCompleteProfile φ (by omega)).partnerRank k ↔ φ.Satisfiable) ∧
    (WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ k))))
      (cleanCompleteProfile φ (by omega)).partnerRank k ↔ φ.Satisfiable) ∧
    ((∃ μ : Matching (Fin (Fintype.card (CleanV φ k))),
        IsKStable (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ k))))
          (cleanCompleteProfile φ (by omega)).partnerRank k μ) ↔ φ.Satisfiable) := by
  have hk1 : 1 ≤ k := by omega
  have hcomp := weakConverges_cleanCompleteProfile_iff φ hk
  refine ⟨hcomp, ?_, ?_⟩
  · constructor
    · rintro ⟨μ', _, hs'⟩
      have hst : ∃ μ : Matching (CleanV φ k),
          IsKStable ⊤ (cleanProfileComp φ hk1).rank k μ :=
        (exists_isKStable_completeProfile_iff_top (cleanProfileComp φ hk1)
          (Fintype.equivFin (CleanV φ k)).symm k).mp ⟨μ', hs'⟩
      obtain ⟨μ, hμ⟩ := hst
      exact cleanComp_isKStable_sound hk1 hμ
    · intro hsat
      exact hcomp.mpr hsat (emptyMatching _) (isAcceptable_top _)
  · constructor
    · rintro ⟨μ', hs'⟩
      have hst : ∃ μ : Matching (CleanV φ k),
          IsKStable ⊤ (cleanProfileComp φ hk1).rank k μ :=
        (exists_isKStable_completeProfile_iff_top (cleanProfileComp φ hk1)
          (Fintype.equivFin (CleanV φ k)).symm k).mp ⟨μ', hs'⟩
      obtain ⟨μ, hμ⟩ := hst
      exact cleanComp_isKStable_sound hk1 hμ
    · intro hsat
      obtain ⟨μ', _, hs'⟩ := hcomp.mpr hsat (emptyMatching _) (isAcceptable_top _)
      exact ⟨μ', hs'⟩

end MainTheorems

end Roommates.Convergence.WeakProfileEachStart
