import RoommatesGraph.TrapObstruction
import RoommatesGraph.SmallTight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Explicit `2k`-regular family on `6k - 11` vertices with threshold `k + 1`

Using the interlocking multi-trap obstruction lemma (`not_isKStable_of_interlocking_traps` in
`RoommatesGraph.TrapObstruction`) with `|R 0| = 2`, `|R 1| = 1`, `|R 2| = 1`, and straddling mate
pairs `(r0a, t0a)`, `(r0b, t0b)`, `(s1, s2)` across the three traps `T 0, T 1, T 2`, we construct
for `k = 4` and every `k ≥ 6` an explicit `2k`-regular simple graph `InterlockingTight.G k` on
`6k - 11` vertices with `graphThreshold (InterlockingTight.G k) = k + 1`.

This breaks the `6k - 9` minimality barrier of disjoint-mate traps (`TrapObstructionMin.lean`,
Theorem 24) by `2` vertices for `k = 4` and all `k ≥ 6`. In particular, at `k = 4` it produces
an `8`-regular `13`-vertex graph with threshold `5` (`f(4) ≤ 13`, proved in Lean), which together
with the separately computed `12`-vertex `Δ ≤ 8` lower bound (`f(4) ≥ 13`, COMPUTED + Lean
reductions, `tools/data/results_n12_nonreg.jsonl.gz`) settles `f(4) = 13`.
-/

namespace Roommates

namespace InterlockingTight

/-- The 10 core pad vertices (5 mate pairs: `(r0a, t0a)`, `(r0b, t0b)`, `(r1, t1)`, `(r2, t2)`,
`(s1, s2)`). -/
inductive Core : Type
  | r0a | t0a | r0b | t0b | r1 | t1 | r2 | t2 | s1 | s2
  deriving DecidableEq

private def coreToFin : Core → Fin 10
  | .r0a => 0 | .t0a => 1 | .r0b => 2 | .t0b => 3 | .r1 => 4
  | .t1  => 5 | .r2  => 6 | .t2  => 7 | .s1  => 8 | .s2 => 9

private def finToCore : Fin 10 → Core
  | ⟨0, _⟩ => .r0a | ⟨1, _⟩ => .t0a | ⟨2, _⟩ => .r0b | ⟨3, _⟩ => .t0b | ⟨4, _⟩ => .r1
  | ⟨5, _⟩ => .t1  | ⟨6, _⟩ => .r2  | ⟨7, _⟩ => .t2  | ⟨8, _⟩ => .s1  | ⟨9, _⟩ => .s2

private def coreEquiv : Core ≃ Fin 10 where
  toFun := coreToFin
  invFun := finToCore
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Core := Fintype.ofEquiv (Fin 10) coreEquiv.symm

/-- Pad vertices for parameter `k`: `10` core pads plus `3 * (k - 4)` extension mate pairs. -/
inductive Pad (k : ℕ) : Type
  | core : Core → Pad k
  | extA : Fin 3 → Fin (k - 4) → Pad k
  | extW : Fin 3 → Fin (k - 4) → Pad k
  deriving DecidableEq

private def padEquiv (k : ℕ) :
    Pad k ≃ Core ⊕ (Fin 3 × Fin (k - 4)) ⊕ (Fin 3 × Fin (k - 4)) where
  toFun
    | .core c => .inl c
    | .extA r j => .inr (.inl (r, j))
    | .extW r j => .inr (.inr (r, j))
  invFun
    | .inl c => .core c
    | .inr (.inl (r, j)) => .extA r j
    | .inr (.inr (r, j)) => .extW r j
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with c | ⟨r, j⟩ | ⟨r, j⟩ <;> rfl

instance (k : ℕ) : Fintype (Pad k) :=
  Fintype.ofEquiv _ (padEquiv k).symm

/-- Vertex type: `3` party vertices plus `10 + 6 * (k - 4) = 6 * k - 14` pad vertices. -/
abbrev V (k : ℕ) : Type := Fin 3 ⊕ Pad k

/-- Party vertex `b r` (`r : Fin 3`). -/
abbrev b {k : ℕ} (r : Fin 3) : V k := Sum.inl r

/-- Exact vertex count: `|V k| = 6 * k - 11` for every `k ≥ 4`. -/
theorem card_V {k : ℕ} (hk : 4 ≤ k) : Fintype.card (V k) = 6 * k - 11 := by
  have hcore : Fintype.card Core = 10 := by
    rw [Fintype.card_congr coreEquiv, Fintype.card_fin]
  have hpad : Fintype.card (Pad k) = 10 + 6 * (k - 4) := by
    rw [Fintype.card_congr (padEquiv k)]
    simp [Fintype.card_sum, Fintype.card_prod, hcore]
    omega
  rw [Fintype.card_sum, Fintype.card_fin, hpad]
  omega

/-- Pad predicate. -/
def isPad {k : ℕ} : V k → Prop
  | .inl _ => False
  | .inr _ => True

private def coreMate : Core → Core
  | .r0a => .t0a | .t0a => .r0a
  | .r0b => .t0b | .t0b => .r0b
  | .r1  => .t1  | .t1  => .r1
  | .r2  => .t2  | .t2  => .r2
  | .s1  => .s2  | .s2  => .s1

private theorem coreMate_invol (c : Core) : coreMate (coreMate c) = c := by
  cases c <;> rfl

private theorem coreMate_ne (c : Core) : coreMate c ≠ c := by
  cases c <;> decide

/-- Mate involution on pads. -/
def matePad {k : ℕ} : Pad k → Pad k
  | .core c => .core (coreMate c)
  | .extA r j => .extW r j
  | .extW r j => .extA r j

private theorem matePad_invol {k : ℕ} (p : Pad k) : matePad (matePad p) = p := by
  cases p with
  | core c => simp [matePad, coreMate_invol]
  | extA _ _ => rfl
  | extW _ _ => rfl

private theorem matePad_ne {k : ℕ} (p : Pad k) : matePad p ≠ p := by
  cases p with
  | core c => intro h; exact coreMate_ne c (Pad.core.inj h)
  | extA _ _ => intro h; cases h
  | extW _ _ => intro h; cases h

/-- Mate involution on `V k` (fixes party vertices, pairs pads). -/
def mate {k : ℕ} : V k → V k
  | .inl r => .inl r
  | .inr p => .inr (matePad p)

private theorem mate_invol {k : ℕ} (x : V k) : mate (mate x) = x := by
  cases x with
  | inl _ => rfl
  | inr p => simp [mate, matePad_invol]

private theorem isPad_mate {k : ℕ} {x : V k} (hx : isPad x) : isPad (mate x) := by
  cases x with
  | inl _ => exact False.elim hx
  | inr _ => trivial

private theorem isPad_ne_b {k : ℕ} {x : V k} (hx : isPad x) (r : Fin 3) : x ≠ b r := by
  cases x with
  | inl _ => exact False.elim hx
  | inr _ => intro h; cases h

/-! ### Traps `T r`, R-sets `R r`, and party-pad adjacency -/

/-- Boolean membership of core vertex in trap `T r`. -/
def inTCore (r : Fin 3) (c : Core) : Bool :=
  match r.val, c with
  | 0, .t0a => true | 0, .t0b => true
  | 1, .t1 => true  | 1, .r0a => true | 1, .s1 => true
  | 2, .t2 => true  | 2, .r0b => true | 2, .s2 => true
  | _, _ => false

/-- Membership of pad `p` in trap `T r`. -/
def inTB {k : ℕ} (r : Fin 3) : Pad k → Bool
  | .core c => inTCore r c
  | .extA s _ => decide (s = r)
  | .extW _ _ => false

/-- Membership of pad `p` in trap `T r`. -/
abbrev inT {k : ℕ} (r : Fin 3) (p : Pad k) : Prop := inTB r p = true

/-- Boolean membership of core vertex in `R r`. -/
def inRCore (r : Fin 3) (c : Core) : Bool :=
  match r.val, c with
  | 0, .r0a => true | 0, .r0b => true
  | 1, .r1 => true
  | 2, .r2 => true
  | _, _ => false

/-- Membership of pad `p` in `R r` (the pads ranking `b r` in their top `k`). -/
def inRB {k : ℕ} (r : Fin 3) : Pad k → Bool
  | .core c => inRCore r c
  | .extA _ _ => false
  | .extW _ _ => false

/-- Membership of pad `p` in `R r`. -/
abbrev inR {k : ℕ} (r : Fin 3) (p : Pad k) : Prop := inRB r p = true

private theorem inT_disj {k : ℕ} {r s : Fin 3} {p : Pad k} (hr : inT r p) (hs : inT s p) :
    r = s := by
  rcases p with c | ⟨u, _⟩ | _
  · change inTCore r c = true at hr
    change inTCore s c = true at hs
    revert r s c hr hs; decide
  · simp [inT, inTB] at hr hs; exact hr.symm.trans hs
  · simp [inT, inTB] at hr

private theorem inR_not_inT_same {k : ℕ} {r : Fin 3} {p : Pad k} (hR : inR r p) : ¬ inT r p := by
  rcases p with c | _ | _
  · change inRCore r c = true at hR
    change ¬ (inTCore r c = true)
    revert r c hR; decide
  · simp [inR, inRB] at hR
  · simp [inR, inRB] at hR

private theorem inR_mate_inT {k : ℕ} {r : Fin 3} {p : Pad k} (hR : inR r p) : inT r (matePad p) := by
  rcases p with c | _ | _
  · change inRCore r c = true at hR
    change inTCore r (coreMate c) = true
    revert r c hR; decide
  · simp [inR, inRB] at hR
  · simp [inR, inRB] at hR

/-- Party-pad adjacency predicate `partyPad r p` (edges between `b r` and pad `p`). -/
def partyPadB {k : ℕ} (r : Fin 3) (p : Pad k) : Bool :=
  match r.val with
  | 0 => inTB 0 p || decide (p = .core .t1) || decide (p = .core .t2) ||
      (match p with | .extW s _ => decide (s = 0) | _ => false) || inRB 0 p
  | 1 => inTB 1 p || inTB 0 p || inRB 1 p
  | _ => inTB 2 p || inTB 0 p || inRB 2 p

/-- Party-pad adjacency predicate `partyPad r p`. -/
abbrev partyPad {k : ℕ} (r : Fin 3) (p : Pad k) : Prop := partyPadB r p = true

private theorem partyPad_zero_iff {k : ℕ} (p : Pad k) :
    partyPad 0 p ↔ inT 0 p ∨ p = .core .t1 ∨ p = .core .t2 ∨ (∃ j, p = .extW 0 j) ∨ inR 0 p := by
  rcases p with c | ⟨s, j⟩ | ⟨s, j⟩
  · simp [partyPad, partyPadB, inT, inR, or_assoc]
  · simp [partyPad, partyPadB, inT, inR]
  · simp only [partyPad, partyPadB, inT, inTB, inR, inRB, Bool.false_or, Bool.or_false,
      reduceCtorEq, decide_false, decide_eq_true_eq, Pad.extW.injEq, false_or, or_false]
    constructor
    · intro hs; subst hs; exact ⟨j, rfl, rfl⟩
    · rintro ⟨_, hs, _⟩; exact hs

private theorem partyPad_one_iff {k : ℕ} (p : Pad k) :
    partyPad 1 p ↔ inT 1 p ∨ inT 0 p ∨ inR 1 p := by
  simp [partyPad, partyPadB, inT, inR, or_assoc]

private theorem partyPad_two_iff {k : ℕ} (p : Pad k) :
    partyPad 2 p ↔ inT 2 p ∨ inT 0 p ∨ inR 2 p := by
  simp [partyPad, partyPadB, inT, inR, or_assoc]

private theorem inT_imp_partyPad {k : ℕ} {r : Fin 3} {p : Pad k} (h : inT r p) : partyPad r p := by
  fin_cases r
  · exact (partyPad_zero_iff p).mpr (Or.inl h)
  · exact (partyPad_one_iff p).mpr (Or.inl h)
  · exact (partyPad_two_iff p).mpr (Or.inl h)

private theorem inR_imp_partyPad {k : ℕ} {r : Fin 3} {p : Pad k} (h : inR r p) : partyPad r p := by
  fin_cases r
  · exact (partyPad_zero_iff p).mpr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact (partyPad_one_iff p).mpr (Or.inr (Or.inr h))
  · exact (partyPad_two_iff p).mpr (Or.inr (Or.inr h))

/-! ### Directed pad-to-pad orientation `padOut` -/

/-- Layer 2 (trap-closure arcs): directed arcs into `T 0 ∪ T 1 ∪ T 2`. -/
def trapArc {k : ℕ} (p q : Pad k) : Prop :=
  (inT 0 q ∧ inT 0 (matePad p) ∧ p ≠ matePad q) ∨
  (inT 1 q ∧ ((inT 1 (matePad p) ∧ p ≠ matePad q) ∨ (q ≠ .core .t1 ∧ p = .core .t1))) ∨
  (inT 2 q ∧ ((inT 2 (matePad p) ∧ p ≠ matePad q) ∨ (q ≠ .core .t2 ∧ p = .core .t2)))

instance {k : ℕ} (p q : Pad k) : Decidable (trapArc p q) := by
  unfold trapArc; exact inferInstance

/-- Cyclic `3`-shift relation on `Fin m` (`i ∈ {j, j+1, j+2} mod m`). -/
def shift3 {m : ℕ} (j i : Fin m) : Prop :=
  i.val = j.val ∨ i.val = (j.val + 1) % m ∨ i.val = (j.val + 2) % m

instance {m : ℕ} (j i : Fin m) : Decidable (shift3 j i) := by
  unfold shift3; exact inferInstance

/-- Layer 3 (`k = 6`, `m = 2`) core-to-core arcs. -/
def extraCore6 : Core → Core → Bool
  | .t0a, .r1 => true | .r0b, .r1 => true
  | .t0b, .r2 => true | .r0a, .r2 => true
  | _, _ => false

/-- Layer 3 (`k = 6`, `m = 2`) boolean adjacency into `F = {r1, r2} ∪ extW`. -/
def extraArc6B {k : ℕ} (p q : Pad k) : Bool :=
  match p with
  | .core cp =>
    match q with
    | .core cq => extraCore6 cp cq
    | .extA _ _ => false
    | .extW rq jq =>
      match cp, rq.val with
      | .t2, 1 => decide (jq.val = 0)
      | .s2, 1 => decide (jq.val = 1)
      | .t1, 2 => decide (jq.val = 0)
      | .s1, 2 => decide (jq.val = 1)
      | _, _ => false
  | .extA rp jp =>
    match q with
    | .core cq =>
      match rp.val, cq with
      | 0, .r1 => decide (jp.val = 0)
      | 0, .r2 => decide (jp.val = 1)
      | 1, .r2 => true
      | 2, .r1 => true
      | _, _ => false
    | .extA _ _ => false
    | .extW rq _ => decide (rp ≠ rq)
  | .extW rp jp =>
    match q with
    | .core cq =>
      match rp.val, cq with
      | 1, .r2 => decide (jp.val = 0)
      | 2, .r1 => decide (jp.val = 1)
      | _, _ => false
    | .extA _ _ => false
    | .extW rq jq =>
      match rp.val, rq.val with
      | 0, 1 => decide (jp = jq)
      | 0, 2 => decide (jp = jq)
      | 1, 0 => decide (jp.val = 1 ∧ jq.val = 0)
      | 2, 0 => decide (jp.val = 0 ∧ jq.val = 1)
      | _, _ => false

abbrev extraArc6 {k : ℕ} (p q : Pad k) : Prop := extraArc6B p q = true

/-- Layer 3 (`k = 4` and `k ≥ 7`) core-to-core arcs. -/
def extraCoreGen : Core → Core → Bool
  | .t0a, .r1 => true | .r0b, .r1 => true | .t2, .r1 => true | .s2, .r1 => true
  | .t0b, .r2 => true | .r0a, .r2 => true | .t1, .r2 => true | .s1, .r2 => true
  | _, _ => false

/-- Layer 3 (`k = 4` and all `k ≥ 7`) boolean adjacency into `F = {r1, r2} ∪ extW`. -/
def extraArcGenB {k : ℕ} (p q : Pad k) : Bool :=
  match p with
  | .core cp =>
    match q with
    | .core cq => extraCoreGen cp cq
    | _ => false
  | .extA rp jp =>
    match q with
    | .extW rq jq =>
      match rp.val, rq.val with
      | 0, 1 => true
      | 0, 2 => decide (shift3 jp jq)
      | 1, 2 => true
      | 1, 0 => decide (shift3 jp jq)
      | 2, 0 => true
      | 2, 1 => decide (shift3 jp jq)
      | _, _ => false
    | _ => false
  | .extW rp jp =>
    match q with
    | .core cq =>
      match rp.val, cq with
      | 1, .r2 => true
      | 2, .r1 => true
      | _, _ => false
    | .extW rq jq =>
      match rp.val, rq.val with
      | 0, 1 => decide (jp = jq)
      | 0, 2 => decide (jp = jq)
      | _, _ => false
    | _ => false

abbrev extraArcGen {k : ℕ} (p q : Pad k) : Prop := extraArcGenB p q = true

/-- Layer 3 directed arcs into `F`. -/
def extraArc (k : ℕ) (p q : Pad k) : Prop :=
  if k = 6 then extraArc6 p q else extraArcGen p q

instance (k : ℕ) (p q : Pad k) : Decidable (extraArc k p q) := by
  unfold extraArc; exact inferInstance

/-- Full directed pad-to-pad orientation `padOut k p q`. -/
def padOut (k : ℕ) (p q : Pad k) : Prop :=
  trapArc p q ∨ extraArc k p q

instance (k : ℕ) (p q : Pad k) : Decidable (padOut k p q) := by
  unfold padOut; exact inferInstance

/-! ### Structural properties of `trapArc`, `extraArc`, and `padOut` -/

private theorem extraArc6_not_inT {k : ℕ} {p q : Pad k} (h : extraArc6 p q) (r : Fin 3) :
    ¬ inT r q := by
  rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
  · rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩
    · change extraCore6 cp cq = true at h
      change ¬ (inTCore r cq = true)
      revert cp cq r h; decide
    · fin_cases rp <;> cases cq <;> fin_cases r <;> simp [extraArc6, extraArc6B, inT, inTB, inTCore] at h ⊢
    · fin_cases rp <;> cases cq <;> fin_cases r <;> simp [extraArc6, extraArc6B, inT, inTB, inTCore] at h ⊢
  · rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩ <;> simp [extraArc6, extraArc6B] at h
  · simp [inT, inTB]

private theorem extraArcGen_not_inT {k : ℕ} {p q : Pad k} (h : extraArcGen p q) (r : Fin 3) :
    ¬ inT r q := by
  rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
  · rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩
    · change extraCoreGen cp cq = true at h
      change ¬ (inTCore r cq = true)
      revert cp cq r h; decide
    · simp [extraArcGen, extraArcGenB] at h
    · fin_cases rp <;> cases cq <;> fin_cases r <;> simp [extraArcGen, extraArcGenB, inT, inTB, inTCore] at h ⊢
  · rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩ <;> simp [extraArcGen, extraArcGenB] at h
  · simp [inT, inTB]

private theorem extraArc_not_inT {k : ℕ} {p q : Pad k} (h : extraArc k p q) (r : Fin 3) :
    ¬ inT r q := by
  unfold extraArc at h
  split_ifs at h
  · exact extraArc6_not_inT h r
  · exact extraArcGen_not_inT h r

private theorem extraArc6_not_same_trap {k : ℕ} {p q : Pad k} (h : extraArc6 p q) (r : Fin 3)
    (hp : inT r p) : ¬ inT r (matePad q) := by
  rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩
  · rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
    · change extraCore6 cp cq = true at h
      change inTCore r cp = true at hp
      change ¬ (inTCore r (coreMate cq) = true)
      revert cp cq r h hp; decide
    · simp [extraArc6, extraArc6B] at h
    · fin_cases rq <;> cases cp <;> fin_cases r <;> simp [extraArc6, extraArc6B, inT, inTB, inTCore, matePad] at h hp ⊢
  · rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
    · fin_cases rp <;> cases cq <;> fin_cases r <;>
        simp [extraArc6, extraArc6B, inT, inTB, inTCore, matePad, coreMate] at h hp ⊢
    · simp [extraArc6, extraArc6B] at h
    · fin_cases rp <;> fin_cases rq <;> fin_cases r <;> simp [extraArc6, extraArc6B, inT, inTB, matePad] at h hp ⊢
  · simp [inT, inTB] at hp

private theorem extraArcGen_not_same_trap {k : ℕ} {p q : Pad k} (h : extraArcGen p q) (r : Fin 3)
    (hp : inT r p) : ¬ inT r (matePad q) := by
  rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩
  · rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
    · change extraCoreGen cp cq = true at h
      change inTCore r cp = true at hp
      change ¬ (inTCore r (coreMate cq) = true)
      revert cp cq r h hp; decide
    · simp [extraArcGen, extraArcGenB] at h
    · simp [extraArcGen, extraArcGenB] at h
  · rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
    · simp [extraArcGen, extraArcGenB] at h
    · simp [extraArcGen, extraArcGenB] at h
    · fin_cases rp <;> fin_cases rq <;> fin_cases r <;> simp [extraArcGen, extraArcGenB, inT, inTB, matePad] at h hp ⊢
  · simp [inT, inTB] at hp

private theorem extraArc_not_same_trap {k : ℕ} {p q : Pad k} (h : extraArc k p q) (r : Fin 3)
    (hp : inT r p) : ¬ inT r (matePad q) := by
  unfold extraArc at h
  split_ifs at h
  · exact extraArc6_not_same_trap h r hp
  · exact extraArcGen_not_same_trap h r hp

private theorem trapArc_ne_self {k : ℕ} {p : Pad k} : ¬ trapArc p p := by
  intro h
  rcases p with c | ⟨s, j⟩ | ⟨s, j⟩
  · rcases h with ⟨h1, h2, _⟩ | ⟨h1, ⟨h2, _⟩ | ⟨hne, heq⟩⟩ | ⟨h1, ⟨h2, _⟩ | ⟨hne, heq⟩⟩
    · exact (by decide : ∀ x : Core, ¬ (inTCore 0 x = true ∧ inTCore 0 (coreMate x) = true)) c ⟨h1, h2⟩
    · exact (by decide : ∀ x : Core, ¬ (inTCore 1 x = true ∧ inTCore 1 (coreMate x) = true)) c ⟨h1, h2⟩
    · exact hne heq
    · exact (by decide : ∀ x : Core, ¬ (inTCore 2 x = true ∧ inTCore 2 (coreMate x) = true)) c ⟨h1, h2⟩
    · exact hne heq
  · rcases h with ⟨_, h2, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, heq⟩⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, heq⟩⟩
    · simp [matePad, inT, inTB] at h2
    · simp [matePad, inT, inTB] at h2
    · cases heq
    · simp [matePad, inT, inTB] at h2
    · cases heq
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [inT, inTB] at h1

private theorem extraArc_ne_self {k : ℕ} {p : Pad k} : ¬ extraArc k p p := by
  unfold extraArc
  split_ifs
  · rcases p with c | ⟨s, _⟩ | ⟨s, _⟩
    · change ¬ (extraCore6 c c = true); revert c; decide
    · simp [extraArc6, extraArc6B]
    · fin_cases s <;> simp [extraArc6, extraArc6B]
  · rcases p with c | ⟨s, _⟩ | ⟨s, _⟩
    · change ¬ (extraCoreGen c c = true); revert c; decide
    · simp [extraArcGen, extraArcGenB]
    · fin_cases s <;> simp [extraArcGen, extraArcGenB]

private theorem padOut_ne_self {k : ℕ} {p : Pad k} : ¬ padOut k p p := by
  rintro (h | h)
  · exact trapArc_ne_self h
  · exact extraArc_ne_self h

private theorem trapArc_ne_mate {k : ℕ} {p q : Pad k} (h : trapArc p q) : q ≠ matePad p := by
  rintro rfl
  rcases h with ⟨_, _, hne⟩ | ⟨_, ⟨_, hne⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, hne⟩ | ⟨_, rfl⟩⟩
  · exact hne (matePad_invol p).symm
  · exact hne (matePad_invol p).symm
  · simp [inT, inTB, inTCore, matePad, coreMate] at *
  · exact hne (matePad_invol p).symm
  · simp [inT, inTB, inTCore, matePad, coreMate] at *

private theorem extraArc_ne_mate {k : ℕ} {p q : Pad k} (h : extraArc k p q) : q ≠ matePad p := by
  rintro rfl
  unfold extraArc at h
  split_ifs at h
  · rcases p with c | ⟨s, _⟩ | ⟨s, _⟩
    · change extraCore6 c (coreMate c) = true at h; revert c h; decide
    · simp [matePad, extraArc6, extraArc6B] at h
    · simp [matePad, extraArc6, extraArc6B] at h
  · rcases p with c | ⟨s, _⟩ | ⟨s, _⟩
    · change extraCoreGen c (coreMate c) = true at h; revert c h; decide
    · fin_cases s <;> simp [matePad, extraArcGen, extraArcGenB] at h
    · simp [matePad, extraArcGen, extraArcGenB] at h

private theorem padOut_ne_mate {k : ℕ} {p q : Pad k} (h : padOut k p q) : q ≠ matePad p := by
  rcases h with h | h
  · exact trapArc_ne_mate h
  · exact extraArc_ne_mate h

private theorem trapArc_core_asym : ∀ cp cq : Core,
    ((inTCore 0 cq = true ∧ inTCore 0 (coreMate cp) = true ∧ cp ≠ coreMate cq) ∨
     (inTCore 1 cq = true ∧ ((inTCore 1 (coreMate cp) = true ∧ cp ≠ coreMate cq) ∨ (cq ≠ .t1 ∧ cp = .t1))) ∨
     (inTCore 2 cq = true ∧ ((inTCore 2 (coreMate cp) = true ∧ cp ≠ coreMate cq) ∨ (cq ≠ .t2 ∧ cp = .t2)))) →
    ((inTCore 0 cp = true ∧ inTCore 0 (coreMate cq) = true ∧ cq ≠ coreMate cp) ∨
     (inTCore 1 cp = true ∧ ((inTCore 1 (coreMate cq) = true ∧ cq ≠ coreMate cp) ∨ (cp ≠ .t1 ∧ cq = .t1))) ∨
     (inTCore 2 cp = true ∧ ((inTCore 2 (coreMate cq) = true ∧ cq ≠ coreMate cp) ∨ (cp ≠ .t2 ∧ cq = .t2)))) →
    False := by decide

private theorem trapArc_asym {k : ℕ} {p q : Pad k} (h1 : trapArc p q) (h2 : trapArc q p) : False := by
  have hcore_of_both : ∀ {u v : Pad k}, trapArc u v → trapArc v u → ∃ c : Core, u = .core c := by
    intro u v huv hvu
    rcases u with c | ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨c, rfl⟩
    · exfalso
      rcases huv with ⟨_, hmu, _⟩ | ⟨_, ⟨hmu, _⟩ | ⟨_, hEq⟩⟩ | ⟨_, ⟨hmu, _⟩ | ⟨_, hEq⟩⟩
      · simp [matePad, inT, inTB] at hmu
      · simp [matePad, inT, inTB] at hmu
      · cases hEq
      · simp [matePad, inT, inTB] at hmu
      · cases hEq
    · exfalso
      rcases hvu with ⟨hu, _, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [inT, inTB] at hu
  obtain ⟨cp, rfl⟩ := hcore_of_both h1 h2
  obtain ⟨cq, rfl⟩ := hcore_of_both h2 h1
  simp only [trapArc, inT, inTB, matePad, ne_eq, Pad.core.injEq] at h1 h2
  exact trapArc_core_asym cp cq h1 h2

private theorem extraArc6_asym {k : ℕ} {p q : Pad k} (h1 : extraArc6 p q) (h2 : extraArc6 q p) :
    False := by
  rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩ <;> rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
  · change extraCore6 cp cq = true at h1
    change extraCore6 cq cp = true at h2
    revert cp cq h1 h2; decide
  · simp [extraArc6, extraArc6B] at h1
  · fin_cases rq <;> cases cp <;> simp [extraArc6, extraArc6B] at h1 h2
  · simp [extraArc6, extraArc6B] at h2
  · simp [extraArc6, extraArc6B] at h1
  · simp [extraArc6, extraArc6B] at h2
  · fin_cases rp <;> cases cq <;> simp [extraArc6, extraArc6B] at h1 h2
  · simp [extraArc6, extraArc6B] at h1
  · fin_cases rp <;> fin_cases rq <;> simp [extraArc6, extraArc6B] at h1 h2
    all_goals (try subst_vars; omega)

private theorem extraArcGen_asym {k : ℕ} {p q : Pad k} (h1 : extraArcGen p q) (h2 : extraArcGen q p) :
    False := by
  rcases p with cp | ⟨rp, jp⟩ | ⟨rp, jp⟩ <;> rcases q with cq | ⟨rq, jq⟩ | ⟨rq, jq⟩
  · change extraCoreGen cp cq = true at h1
    change extraCoreGen cq cp = true at h2
    revert cp cq h1 h2; decide
  · simp [extraArcGen, extraArcGenB] at h1
  · simp [extraArcGen, extraArcGenB] at h1
  · simp [extraArcGen, extraArcGenB] at h1
  · simp [extraArcGen, extraArcGenB] at h1
  · simp [extraArcGen, extraArcGenB] at h2
  · simp [extraArcGen, extraArcGenB] at h2
  · simp [extraArcGen, extraArcGenB] at h1
  · fin_cases rp <;> fin_cases rq <;> simp [extraArcGen, extraArcGenB] at h1 h2

private theorem trapArc_not_extraArc_rev {k : ℕ} {p q : Pad k} (h1 : trapArc p q)
    (h2 : extraArc k q p) : False := by
  rcases h1 with ⟨hq0, hmp0, _⟩ | ⟨hq1, ⟨hmp1, _⟩ | ⟨_, rfl⟩⟩ | ⟨hq2, ⟨hmp2, _⟩ | ⟨_, rfl⟩⟩
  · exact extraArc_not_same_trap h2 0 hq0 hmp0
  · exact extraArc_not_same_trap h2 1 hq1 hmp1
  · exact extraArc_not_inT h2 1 rfl
  · exact extraArc_not_same_trap h2 2 hq2 hmp2
  · exact extraArc_not_inT h2 2 rfl

private theorem padOut_asym {k : ℕ} {p q : Pad k} (h1 : padOut k p q) (h2 : padOut k q p) :
    False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact trapArc_asym h1 h2
  · exact trapArc_not_extraArc_rev h1 h2
  · exact trapArc_not_extraArc_rev h2 h1
  · unfold extraArc at h1 h2
    split_ifs at h1 h2
    · exact extraArc6_asym h1 h2
    · exact extraArcGen_asym h1 h2

/-! ### Simple graph `InterlockingTight.G k` -/

/-- The `2k`-regular simple graph on `6k - 11` vertices (`k = 4` or `k ≥ 6`). -/
def G (k : ℕ) : SimpleGraph (V k) where
  Adj x y := match x, y with
    | .inl r, .inl s => r ≠ s
    | .inl r, .inr p => partyPad r p
    | .inr p, .inl r => partyPad r p
    | .inr p, .inr q => q = matePad p ∨ padOut k p q ∨ padOut k q p
  symm x y h := by
    cases x <;> cases y
    · exact Ne.symm h
    · exact h
    · exact h
    · rcases h with rfl | h | h
      · exact Or.inl (matePad_invol _).symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  loopless x h := by
    cases x with
    | inl r => exact h rfl
    | inr p =>
      rcases h with h | h | h
      · exact matePad_ne p h.symm
      · exact padOut_ne_self h
      · exact padOut_ne_self h

instance (k : ℕ) : DecidableRel (G k).Adj := fun x y => by
  cases x <;> cases y <;> dsimp only [G] <;> exact inferInstance

/-! ### Injective index and band decomposition -/

private def toIdx {k : ℕ} : V k → ℕ
  | .inl r => r.val
  | .inr (.core c) => 3 + (coreToFin c).val
  | .inr (.extA r j) => 13 + r.val * (k - 4) + j.val
  | .inr (.extW r j) => 13 + 3 * (k - 4) + r.val * (k - 4) + j.val

private theorem toIdx_injective {k : ℕ} : Function.Injective (toIdx (k := k)) := by
  intro x y h
  rcases x with ⟨rx, hrx⟩ | (cx | ⟨⟨rx, hrx⟩, jx⟩ | ⟨⟨rx, hrx⟩, jx⟩) <;>
    rcases y with ⟨ry, hry⟩ | (cy | ⟨⟨ry, hry⟩, jy⟩ | ⟨⟨ry, hry⟩, jy⟩) <;>
    simp only [toIdx] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have := (coreToFin cy).isLt; omega
  · have := jy.isLt; omega
  · have := jy.isLt; omega
  · have := (coreToFin cx).isLt; omega
  · have hc : cx = cy := coreEquiv.injective (Fin.ext (by change (coreToFin cx).val = (coreToFin cy).val; omega))
    exact congrArg (fun c : Core => (Sum.inr (Pad.core c) : V k)) hc
  · have := (coreToFin cx).isLt; have := jy.isLt; omega
  · have := (coreToFin cx).isLt; have := jy.isLt; omega
  · have := jx.isLt; omega
  · have := (coreToFin cy).isLt; have := jx.isLt; omega
  · have hjx := jx.isLt; have hjy := jy.isLt
    have hr : rx = ry := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : rx + 1 ≤ ry := hlt; nlinarith
      · have : ry + 1 ≤ rx := hgt; nlinarith
    subst hr
    exact congrArg₂ (fun r j => (Sum.inr (Pad.extA r j) : V k)) (Fin.ext rfl) (Fin.ext (by omega))
  · have hjx := jx.isLt; have hjy := jy.isLt; nlinarith
  · have := jx.isLt; omega
  · have := (coreToFin cy).isLt; have := jx.isLt; omega
  · have hjx := jx.isLt; have hjy := jy.isLt; nlinarith
  · have hjx := jx.isLt; have hjy := jy.isLt
    have hr : rx = ry := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : rx + 1 ≤ ry := hlt; nlinarith
      · have : ry + 1 ≤ rx := hgt; nlinarith
    subst hr
    exact congrArg₂ (fun r j => (Sum.inr (Pad.extW r j) : V k)) (Fin.ext rfl) (Fin.ext (by omega))

/-- Finset `T r` inside `V k`. -/
def Tset (k : ℕ) (r : Fin 3) : Finset (V k) :=
  Finset.univ.filter (fun x => (match x with | .inl _ => false | .inr p => inTB r p) = true)

/-- Finset `R r` inside `V k`. -/
def Rset (k : ℕ) (r : Fin 3) : Finset (V k) :=
  Finset.univ.filter (fun x => (match x with | .inl _ => false | .inr p => inRB r p) = true)

private theorem mem_Tset_iff {k : ℕ} {r : Fin 3} {x : V k} :
    x ∈ Tset k r ↔ match x with | .inl _ => False | .inr p => inT r p := by
  cases x <;> simp [Tset, inT]

private theorem mem_Rset_iff {k : ℕ} {r : Fin 3} {x : V k} :
    x ∈ Rset k r ↔ match x with | .inl _ => False | .inr p => inR r p := by
  cases x <;> simp [Rset, inR]

/-- Band decomposition for each vertex `x : V k`. -/
def bands (k : ℕ) : V k → List (Finset (V k))
  | .inl ⟨0, _⟩ =>
      [ {b 1},
        Tset k 0,
        {.inr (.core .t1)},
        {b 2},
        Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j)),
        Rset k 0 ]
  | .inl ⟨1, _⟩ =>
      [ {b 2},
        Tset k 1,
        {b 0},
        Tset k 0,
        Rset k 1 ]
  | .inl ⟨2, _⟩ =>
      [ {b 0},
        Tset k 2,
        {b 1},
        Tset k 0,
        Rset k 2 ]
  | .inr p =>
      [ {.inr (matePad p)},
        Finset.univ.filter (fun y : V k =>
          (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p)),
        Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p),
        Finset.univ.filter (fun y : V k =>
          (∃ q, y = .inr q ∧ padOut k q p) ∨
          (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p)) ]

/-! ### Band disjointness and neighborhood coverage -/

theorem bands_pairwise_disjoint {k : ℕ} (x : V k) : (bands k x).Pairwise Disjoint := by
  rcases x with ⟨r, hr⟩ | p
  · have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_Tset_iff, mem_Rset_iff]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; exact h
      · intro h; cases h
      · intro h; cases h
      · rintro (h | ⟨_, h⟩) <;> cases h
      · intro h; exact h
      · intro y hy heq; subst heq; simp [inT, inTB, inTCore] at hy
      · intro y hy heq; subst heq; exact hy
      · rintro y hy (rfl | ⟨_, rfl⟩) <;> simp [inT, inTB, inTCore] at hy
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => exact inR_not_inT_same hy2 hy1
      · intro h; cases h
      · rintro (h | ⟨_, h⟩) <;> cases h
      · intro h; simp [inR, inRB, inRCore] at h
      · rintro (h | ⟨_, h⟩) <;> cases h
      · intro h; exact h
      · refine ⟨by simp [inR, inRB, inRCore], ?_⟩
        rintro _ ⟨_, rfl⟩ h; simp [inR, inRB] at h
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, mem_Tset_iff, mem_Rset_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; exact h
      · intro h; cases h
      · intro h; exact h
      · intro h; exact h
      · intro y hy heq; subst heq; exact hy
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => exact absurd (inT_disj hy1 hy2) (by decide)
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => exact inR_not_inT_same hy2 hy1
      · intro h; exact h
      · intro h; exact h
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => rcases q with c | _ | _ <;>
            first | (cases c <;> simp [inT, inTB, inTCore, inR, inRB, inRCore] at hy1 hy2) | simp [inR, inRB] at hy2
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, mem_Tset_iff, mem_Rset_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; exact h
      · intro h; cases h
      · intro h; exact h
      · intro h; exact h
      · intro y hy heq; subst heq; exact hy
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => exact absurd (inT_disj hy1 hy2) (by decide)
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => exact inR_not_inT_same hy2 hy1
      · intro h; exact h
      · intro h; exact h
      · intro y hy1 hy2; cases y with
        | inl _ => exact hy1
        | inr q => rcases q with c | _ | _ <;>
            first | (cases c <;> simp [inT, inTB, inTCore, inR, inRB, inRCore] at hy1 hy2) | simp [inR, inRB] at hy2
  · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
      Finset.disjoint_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (⟨q, hq, hpo⟩ | ⟨r, hr, _⟩)
      · cases hq; exact padOut_ne_mate hpo rfl
      · cases hr
    · rintro ⟨r, hr, _⟩; cases hr
    · rintro (⟨q, hq, hpo⟩ | ⟨r, hr, _⟩)
      · cases hq; exact padOut_ne_mate hpo (matePad_invol p).symm
      · cases hr
    · rintro y (⟨q, rfl, _⟩ | ⟨r, rfl, hR⟩) ⟨s, hs, hT⟩
      · cases hs
      · cases hs; exact inR_not_inT_same hR hT
    · rintro y (⟨q, rfl, hpo1⟩ | ⟨r, rfl, hR⟩) (⟨q', hq', hpo2⟩ | ⟨s, hs, _, hnR, _⟩)
      · cases hq'; exact padOut_asym hpo1 hpo2
      · cases hs
      · cases hq'
      · cases hs; exact hnR hR
    · rintro y ⟨r, rfl, hT⟩ (⟨q, hq, _⟩ | ⟨s, hs, _, _, hnT⟩)
      · cases hq
      · cases hs; exact hnT hT

theorem bands_cover {k : ℕ} (x y : V k) :
    (G k).Adj x y ↔ ∃ B ∈ bands k x, y ∈ B := by
  rcases x with ⟨r, hr⟩ | p
  · have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · rcases y with ⟨s, hs⟩ | q
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, mem_Tset_iff, mem_Rset_iff, b]
      · simp [G, bands, mem_Tset_iff, mem_Rset_iff, b, partyPad_zero_iff, or_assoc]
    · rcases y with ⟨s, hs⟩ | q
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, mem_Tset_iff, mem_Rset_iff, b]
      · simp [G, bands, mem_Tset_iff, mem_Rset_iff, b, partyPad_one_iff]
    · rcases y with ⟨s, hs⟩ | q
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, mem_Tset_iff, mem_Rset_iff, b]
      · simp [G, bands, mem_Tset_iff, mem_Rset_iff, b, partyPad_two_iff]
  · rcases y with s | q
    · simp only [G, bands, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        reduceCtorEq, false_and, exists_false, false_or, Sum.inl.injEq, exists_eq_left']
      constructor
      · intro hp
        by_cases hR : inR s p
        · exact Or.inl hR
        · by_cases hT : inT s p
          · exact Or.inr (Or.inl hT)
          · exact Or.inr (Or.inr ⟨hp, hR, hT⟩)
      · rintro (hR | hT | ⟨hp, _, _⟩)
        · exact inR_imp_partyPad hR
        · exact inT_imp_partyPad hT
        · exact hp
    · simp only [G, bands, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        reduceCtorEq, false_and, exists_false, or_false, Sum.inr.injEq, exists_eq_left']
      tauto

/-! ### Exact cardinality helpers and `2k`-regularity -/

private theorem card_filter_Pad {k : ℕ} (P : Pad k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun c : Core => P (.core c))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extA 0 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extA 1 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extA 2 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extW 0 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extW 1 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 4) => P (.extW 2 j))).card := by
  let S : Finset (Core ⊕ (Fin 3 × Fin (k - 4)) ⊕ (Fin 3 × Fin (k - 4))) :=
    Finset.univ.filter (fun x => P ((padEquiv k).symm x))
  have h1 : (Finset.univ.filter P).card = S.card := by
    refine Finset.card_bij (fun p _ => padEquiv k p) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ h; exact (padEquiv k).injective h
    · intro x hx
      refine ⟨(padEquiv k).symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
        (padEquiv k).apply_symm_apply x⟩
  have hsplit_sum : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Q : α ⊕ β → Prop) [DecidablePred Q],
      (Finset.univ.filter Q).card =
        (Finset.univ.filter (fun a => Q (.inl a))).card +
        (Finset.univ.filter (fun b => Q (.inr b))).card := by
    intro α β _ _ _ _ Q _
    have hdisj : Disjoint ((Finset.univ.filter (fun a : α => Q (.inl a))).image Sum.inl)
        ((Finset.univ.filter (fun b : β => Q (.inr b))).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hu : Finset.univ.filter Q =
        (Finset.univ.filter (fun a : α => Q (.inl a))).image Sum.inl ∪
        (Finset.univ.filter (fun b : β => Q (.inr b))).image Sum.inr := by
      ext x; rcases x with a | b <;> simp
    rw [hu, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hsplit_fin3 : ∀ (Q : Fin 3 × Fin (k - 4) → Prop) [DecidablePred Q],
      (Finset.univ.filter Q).card =
        (Finset.univ.filter (fun j => Q (0, j))).card +
        (Finset.univ.filter (fun j => Q (1, j))).card +
        (Finset.univ.filter (fun j => Q (2, j))).card := by
    intro Q _
    let f0 := (Finset.univ.filter (fun j : Fin (k - 4) => Q (0, j))).image (fun j => ((0 : Fin 3), j))
    let f1 := (Finset.univ.filter (fun j : Fin (k - 4) => Q (1, j))).image (fun j => ((1 : Fin 3), j))
    let f2 := (Finset.univ.filter (fun j : Fin (k - 4) => Q (2, j))).image (fun j => ((2 : Fin 3), j))
    have hd01 : Disjoint f0 f1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hd02 : Disjoint f0 f2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hd12 : Disjoint f1 f2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hu : Finset.univ.filter Q = f0 ∪ f1 ∪ f2 := by
      ext ⟨⟨r, hr⟩, j⟩
      have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp [f0, f1, f2]
    rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]
    simp [f0, f1, f2, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  rw [h1]
  dsimp only [S]
  rw [hsplit_sum (fun x => P ((padEquiv k).symm x)),
      hsplit_sum (fun x => P ((padEquiv k).symm (.inr x))),
      hsplit_fin3 (fun x => P ((padEquiv k).symm (.inr (.inl x)))),
      hsplit_fin3 (fun x => P ((padEquiv k).symm (.inr (.inr x))))]
  simp only [padEquiv, Equiv.coe_fn_symm_mk]
  omega

private theorem card_filter_V {k : ℕ} (P : V k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun r : Fin 3 => P (.inl r))).card +
      (Finset.univ.filter (fun p : Pad k => P (.inr p))).card := by
  have hdisj : Disjoint ((Finset.univ.filter (fun r : Fin 3 => P (.inl r))).image Sum.inl)
      ((Finset.univ.filter (fun p : Pad k => P (.inr p))).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  have hu : Finset.univ.filter P =
      (Finset.univ.filter (fun r : Fin 3 => P (.inl r))).image Sum.inl ∪
      (Finset.univ.filter (fun p : Pad k => P (.inr p))).image Sum.inr := by
    ext x; rcases x with r | p <;> simp
  rw [hu, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private theorem card_fin_ne {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≠ j)).card = n - 1 := by
  have h : Finset.univ.filter (fun i : Fin n => i ≠ j) = Finset.univ.erase j := by
    ext i; simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private theorem card_fin_ne' {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => j ≠ i)).card = n - 1 := by
  have h : Finset.univ.filter (fun i : Fin n => j ≠ i) = Finset.univ.filter (fun i : Fin n => i ≠ j) := by
    ext i; simp [ne_comm]
  rw [h, card_fin_ne]

private theorem card_fin_eq {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i = j)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin n => i = j) = {j} := by ext i; simp
  rw [h, Finset.card_singleton]

private theorem card_fin_eq' {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => j = i)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin n => j = i) = {j} := by ext i; simp [eq_comm]
  rw [h, Finset.card_singleton]

private theorem card_fin_val_eq {n : ℕ} {a : ℕ} (ha : a < n) :
    (Finset.univ.filter (fun i : Fin n => i.val = a)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin n => i.val = a) = {⟨a, ha⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

private theorem card_shift3_row {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (Finset.univ.filter (fun i : Fin m => shift3 j i)).card = 3 := by
  let a0 : Fin m := j
  let a1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let a2 : Fin m := ⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩
  have hEq : Finset.univ.filter (fun i : Fin m => shift3 j i) = {a0, a1, a2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift3,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a0, a1, a2]
  have h01 : a0 ≠ a1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a0, a1] at hv
    have hj := j.isLt
    by_cases h1 : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : j.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  have h02 : a0 ≠ a2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a0, a2] at hv
    have hj := j.isLt
    by_cases h2 : j.val + 2 < m
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · have hsub : (j.val + 2) % m = j.val + 2 - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hv; omega
  have h12 : a1 ≠ a2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a1, a2] at hv
    have hj := j.isLt
    by_cases h1 : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : j.val + 2 < m
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · have : j.val + 2 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    · have : j.val + 1 = m := by omega
      have h2 : (j.val + 2) % m = 1 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self, h2] at hv; omega
  rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

private theorem card_shift3_col {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (Finset.univ.filter (fun j : Fin m => shift3 j i)).card = 3 := by
  let b0 : Fin m := i
  let b1 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  let b2 : Fin m := ⟨(i.val + m - 2) % m, Nat.mod_lt _ (by omega)⟩
  have hi := i.isLt
  have hEq : Finset.univ.filter (fun j : Fin m => shift3 j i) = {b0, b1, b2} := by
    ext j
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift3,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b0, b1, b2]
    constructor
    · rintro (h | h | h)
      · left; omega
      · right; left
        by_cases hlt : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h
          have : i.val + m - 1 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj1 : j.val + 1 = m := by omega
          rw [hj1, Nat.mod_self] at h
          have : i.val + m - 1 = m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      · right; right
        by_cases hlt : j.val + 2 < m
        · rw [Nat.mod_eq_of_lt hlt] at h
          have : i.val + m - 2 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hmod : (j.val + 2) % m = j.val + 2 - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h
          have : i.val + m - 2 = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj]
    · rintro (h | h | h)
      · left; omega
      · right; left
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show m - 1 + 1 = m by omega, Nat.mod_self, hi0]
        · have hsub : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h
          rw [h, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
      · right; right
        by_cases hi2 : i.val < 2
        · rw [Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show i.val + m - 2 + 2 = i.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        · have hsub : (i.val + m - 2) % m = i.val - 2 := by
            rw [show i.val + m - 2 = (i.val - 2) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h
          rw [h, show i.val - 2 + 2 = i.val by omega, Nat.mod_eq_of_lt hi]
  have h01 : b0 ≠ b1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b0, b1] at hv
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h02 : b0 ≠ b2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b0, b2] at hv
    by_cases hi2 : i.val < 2
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show i.val + m - 2 = (i.val - 2) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h12 : b1 ≠ b2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b1, b2] at hv
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv
      by_cases hi1 : i.val = 1
      · rw [hi1, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + m - 2 = (i.val - 2) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
  rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

/-! ### Exact band cardinalities -/

private theorem card_Tset {k : ℕ} (hk : 4 ≤ k) :
    (Tset k 0).card = k - 2 ∧ (Tset k 1).card = k - 1 ∧ (Tset k 2).card = k - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Tset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inTCore 0 c = true)).card = 2 := by decide
    simp [inTB, hc]; omega
  · unfold Tset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inTCore 1 c = true)).card = 3 := by decide
    simp [inTB, hc]; omega
  · unfold Tset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inTCore 2 c = true)).card = 3 := by decide
    simp [inTB, hc]; omega

private theorem card_Rset {k : ℕ} :
    (Rset k 0).card = 2 ∧ (Rset k 1).card = 1 ∧ (Rset k 2).card = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Rset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inRCore 0 c = true)).card = 2 := by decide
    simp [inRB, hc]
  · unfold Rset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inRCore 1 c = true)).card = 1 := by decide
    simp [inRB, hc]
  · unfold Rset; rw [card_filter_V]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
    rw [card_filter_Pad]
    have hc : (Finset.univ.filter (fun c : Core => inRCore 2 c = true)).card = 1 := by decide
    simp [inRB, hc]

private theorem card_b0_bot_mid {k : ℕ} (hk : 4 ≤ k) :
    (Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j))).card =
      k - 3 := by
  rw [card_filter_V]
  simp only [reduceCtorEq, exists_false, or_false, Finset.filter_false, Finset.card_empty, zero_add]
  rw [card_filter_Pad]
  simp only [Sum.inr.injEq, Pad.core.injEq, Pad.extW.injEq, reduceCtorEq, exists_false, or_false,
    false_or, Finset.filter_false, Finset.card_empty, add_zero]
  have hc : (Finset.univ.filter (fun c : Core => c = .t2)).card = 1 := by decide
  have hw0 : (Finset.univ.filter (fun j : Fin (k - 4) => ∃ i : Fin (k - 4), True ∧ j = i)).card = k - 4 := by
    have hEq : Finset.univ.filter (fun j : Fin (k - 4) => ∃ i : Fin (k - 4), True ∧ j = i) = Finset.univ := by
      ext j; simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have hw1 : (Finset.univ.filter (fun j : Fin (k - 4) => ∃ i : Fin (k - 4), (1 : Fin 3) = 0 ∧ j = i)).card = 0 := by
    simp
  have hw2 : (Finset.univ.filter (fun j : Fin (k - 4) => ∃ i : Fin (k - 4), (2 : Fin 3) = 0 ∧ j = i)).card = 0 := by
    simp
  rw [hc, hw0, hw1, hw2]; omega

private def padOutCoreGenB (cp cq : Core) : Bool :=
  (inTCore 0 cq && inTCore 0 (coreMate cp) && decide (cp ≠ coreMate cq)) ||
  (inTCore 1 cq && ((inTCore 1 (coreMate cp) && decide (cp ≠ coreMate cq)) ||
    (decide (cq ≠ .t1) && decide (cp = .t1)))) ||
  (inTCore 2 cq && ((inTCore 2 (coreMate cp) && decide (cp ≠ coreMate cq)) ||
    (decide (cq ≠ .t2) && decide (cp = .t2)))) ||
  extraCoreGen cp cq

private theorem padOut_core_core_iff {k : ℕ} (hne6 : k ≠ 6) (cp cq : Core) :
    padOut k (.core cp) (.core cq) ↔ padOutCoreGenB cp cq = true := by
  simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB,
    inT, inTB, matePad, padOutCoreGenB, and_assoc, or_assoc]

private def partyCoreB (r : Fin 3) (c : Core) : Bool :=
  match r.val with
  | 0 => inTCore 0 c || decide (c = .t1) || decide (c = .t2) || inRCore 0 c
  | 1 => inTCore 1 c || inTCore 0 c || inRCore 1 c
  | _ => inTCore 2 c || inTCore 0 c || inRCore 2 c

private theorem partyPad_core_iff {k : ℕ} (r : Fin 3) (c : Core) :
    partyPad (k := k) r (.core c) ↔ partyCoreB r c = true := by
  fin_cases r <;> simp [partyPad, partyPadB, partyCoreB, inTB, inRB]

private theorem padOut_extA_core_false {k : ℕ} (hne6 : k ≠ 6) (r : Fin 3) (j : Fin (k - 4)) (c : Core) :
    ¬ padOut k (.extA r j) (.core c) := by
  simp [padOut, trapArc, extraArc, if_neg hne6, extraArcGen, extraArcGenB, inT, inTB, matePad]

private theorem padOut_core_extW_false {k : ℕ} (hne6 : k ≠ 6) (c : Core) (r : Fin 3) (j : Fin (k - 4)) :
    ¬ padOut k (.core c) (.extW r j) := by
  simp [padOut, trapArc, extraArc, if_neg hne6, extraArcGen, extraArcGenB, inT, inTB]

private theorem padOut_extW_core_iff {k : ℕ} (hne6 : k ≠ 6) (r : Fin 3) (j : Fin (k - 4)) (c : Core) :
    padOut k (.extW r j) (.core c) ↔
      inTCore r c = true ∨ (r.val = 1 ∧ c = .r2) ∨ (r.val = 2 ∧ c = .r1) := by
  fin_cases r <;> cases c <;>
    simp [padOut, trapArc, extraArc, if_neg hne6, extraArcGen, extraArcGenB, inT, inTB, inTCore, matePad]

private theorem padOut_core_extA_iff {k : ℕ} (hne6 : k ≠ 6) (c : Core) (r : Fin 3) (j : Fin (k - 4)) :
    padOut k (.core c) (.extA r j) ↔
      inTCore r (coreMate c) = true ∨ (r.val = 1 ∧ c = .t1) ∨ (r.val = 2 ∧ c = .t2) := by
  fin_cases r <;> cases c <;>
    simp [padOut, trapArc, extraArc, if_neg hne6, extraArcGen, extraArcGenB, inT, inTB, inTCore, matePad, coreMate]

private theorem pad_top_card_4 (p : Pad 4) :
    (Finset.univ.filter (fun r : Fin 3 => inR (k := 4) r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut 4 p (.core c))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extA 0 j))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extA 1 j))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extA 2 j))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extW 0 j))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extW 1 j))).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 p (.extW 2 j))).card) = 4 - 1 := by
  haveI : IsEmpty (Fin (4 - 4)) := ⟨fun j => by have := j.isLt; omega⟩
  rcases p with c | ⟨_, j⟩ | ⟨_, j⟩
  · have h0 : ∀ (Q : Fin (4 - 4) → Prop) [DecidablePred Q], (Finset.univ.filter Q).card = 0 := by
      intro Q _; exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    simp only [h0, add_zero]
    cases c <;> decide
  · exact isEmptyElim j
  · exact isEmptyElim j

private theorem pad_top_card_6 (p : Pad 6) :
    (Finset.univ.filter (fun r : Fin 3 => inR (k := 6) r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut 6 p (.core c))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extA 0 j))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extA 1 j))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extA 2 j))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extW 0 j))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extW 1 j))).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 p (.extW 2 j))).card) = 6 - 1 := by
  rcases p with c | ⟨r, j⟩ | ⟨r, j⟩
  · cases c <;> decide
  · fin_cases r <;> fin_cases j <;> decide
  · fin_cases r <;> fin_cases j <;> decide

private theorem pad_top_card_ge7 {k : ℕ} (hk6 : 6 ≤ k) (hk6eq : k ≠ 6) (p : Pad k) :
    (Finset.univ.filter (fun r : Fin 3 => inR (k := k) r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut k p (.core c))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extA 0 j))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extA 1 j))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extA 2 j))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extW 0 j))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extW 1 j))).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k p (.extW 2 j))).card) = k - 1 := by
  have hk7 : 7 ≤ k := by omega
  have hne6 : k ≠ 6 := hk6eq
  rcases p with cp | ⟨r, j⟩ | ⟨r, j⟩
  · have hR_core :
        (Finset.univ.filter (fun r : Fin 3 => inRCore r cp = true)).card +
        (Finset.univ.filter (fun cq : Core => padOutCoreGenB cp cq = true)).card = 3 :=
      (by decide : ∀ c : Core,
        (Finset.univ.filter (fun r : Fin 3 => inRCore r c = true)).card +
        (Finset.univ.filter (fun cq : Core => padOutCoreGenB c cq = true)).card = 3) cp
    have hfc : Finset.univ.filter (fun cq : Core => padOut k (.core cp) (.core cq)) =
        Finset.univ.filter (fun cq : Core => padOutCoreGenB cp cq = true) := by
      ext cq; simp [padOut_core_core_iff hne6]
    have hfR : Finset.univ.filter (fun r : Fin 3 => inR (k := k) r (.core cp)) =
        Finset.univ.filter (fun r : Fin 3 => inRCore r cp = true) := rfl
    rw [hfR, hfc]
    simp only [padOut_core_extA_iff hne6, padOut_core_extW_false hne6]
    have hext :
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 0 (coreMate cp) = true ∨ (0 : Fin 3).val = 1 ∧ cp = .t1 ∨ (0 : Fin 3).val = 2 ∧ cp = .t2)).card +
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 1 (coreMate cp) = true ∨ (1 : Fin 3).val = 1 ∧ cp = .t1 ∨ (1 : Fin 3).val = 2 ∧ cp = .t2)).card +
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 2 (coreMate cp) = true ∨ (2 : Fin 3).val = 1 ∧ cp = .t1 ∨ (2 : Fin 3).val = 2 ∧ cp = .t2)).card =
        k - 4 := by
      cases cp <;> simp [inTCore, coreMate]
    simp only [Finset.filter_false, Finset.card_empty, add_zero]
    omega
  · -- extA r j
    have hR : (Finset.univ.filter (fun s : Fin 3 => inR (k := k) s (.extA r j))).card = 0 := by
      simp [inR, inRB]
    have hc : (Finset.univ.filter (fun c : Core => padOut k (.extA r j) (.core c))).card = 0 := by
      simp [padOut_extA_core_false hne6]
    rw [hR, hc]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr3 with rfl | rfl | rfl <;>
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_shift3_row (by omega) j] <;> omega
  · -- extW r j
    have hR : (Finset.univ.filter (fun s : Fin 3 => inR (k := k) s (.extW r j))).card = 0 := by
      simp [inR, inRB]
    rw [hR]
    simp only [padOut_extW_core_iff hne6]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr3 with rfl | rfl | rfl
    · have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 0 c = true ∨ (0 : Fin 3).val = 1 ∧ c = .r2 ∨ (0 : Fin 3).val = 2 ∧ c = .r1)).card = 2 := by
        decide
      rw [hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_eq' j, card_fin_ne' j]
      omega
    · have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 1 c = true ∨ (1 : Fin 3).val = 1 ∧ c = .r2 ∨ (1 : Fin 3).val = 2 ∧ c = .r1)).card = 4 := by
        decide
      rw [hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_ne' j]
      omega
    · have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 2 c = true ∨ (2 : Fin 3).val = 1 ∧ c = .r2 ∨ (2 : Fin 3).val = 2 ∧ c = .r1)).card = 4 := by
        decide
      rw [hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_ne' j]
      omega

private theorem pad_top_card {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) (p : Pad k) :
    (Finset.univ.filter (fun y : V k =>
      (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p))).card = k - 1 := by
  rw [card_filter_V]
  simp only [reduceCtorEq, false_and, exists_false, or_false, false_or, Sum.inl.injEq,
    Sum.inr.injEq, exists_eq_left']
  rw [card_filter_Pad]
  rcases hk with rfl | hk6
  · exact pad_top_card_4 p
  · by_cases hk6eq : k = 6
    · subst hk6eq; exact pad_top_card_6 p
    · exact pad_top_card_ge7 hk6 hk6eq p

private theorem pad_bot_sum_card_4 (p : Pad 4) :
    (Finset.univ.filter (fun r : Fin 3 => partyPad (k := 4) r p ∧ ¬ inR r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut 4 (.core c) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extA 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extA 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extA 2 j) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extW 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extW 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (4 - 4) => padOut 4 (.extW 2 j) p)).card) = 4 := by
  haveI : IsEmpty (Fin (4 - 4)) := ⟨fun j => by have := j.isLt; omega⟩
  rcases p with c | ⟨_, j⟩ | ⟨_, j⟩
  · have h0 : ∀ (Q : Fin (4 - 4) → Prop) [DecidablePred Q], (Finset.univ.filter Q).card = 0 := by
      intro Q _; exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    simp only [h0, add_zero]
    cases c <;> decide
  · exact isEmptyElim j
  · exact isEmptyElim j

private theorem pad_bot_sum_card_6 (p : Pad 6) :
    (Finset.univ.filter (fun r : Fin 3 => partyPad (k := 6) r p ∧ ¬ inR r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut 6 (.core c) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extA 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extA 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extA 2 j) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extW 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extW 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (6 - 4) => padOut 6 (.extW 2 j) p)).card) = 6 := by
  rcases p with c | ⟨r, j⟩ | ⟨r, j⟩
  · cases c <;> decide
  · fin_cases r <;> fin_cases j <;> decide
  · fin_cases r <;> fin_cases j <;> decide

private theorem pad_bot_sum_card_ge7 {k : ℕ} (hk6 : 6 ≤ k) (hk6eq : k ≠ 6) (p : Pad k) :
    (Finset.univ.filter (fun r : Fin 3 => partyPad (k := k) r p ∧ ¬ inR r p)).card +
      ((Finset.univ.filter (fun c : Core => padOut k (.core c) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extA 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extA 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extA 2 j) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extW 0 j) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extW 1 j) p)).card +
        (Finset.univ.filter (fun j : Fin (k - 4) => padOut k (.extW 2 j) p)).card) = k := by
  have hk7 : 7 ≤ k := by omega
  have hne6 : k ≠ 6 := hk6eq
  rcases p with cp | ⟨r, j⟩ | ⟨r, j⟩
  · have hP_core :
        (Finset.univ.filter (fun r : Fin 3 => partyCoreB r cp = true ∧ ¬ inRCore r cp = true)).card +
        (Finset.univ.filter (fun cq : Core => padOutCoreGenB cq cp = true)).card = 4 :=
      (by decide : ∀ c : Core,
        (Finset.univ.filter (fun r : Fin 3 => partyCoreB r c = true ∧ ¬ inRCore r c = true)).card +
        (Finset.univ.filter (fun cq : Core => padOutCoreGenB cq c = true)).card = 4) cp
    have hfP : Finset.univ.filter (fun r : Fin 3 => partyPad (k := k) r (.core cp) ∧ ¬ inR (k := k) r (.core cp)) =
        Finset.univ.filter (fun r : Fin 3 => partyCoreB r cp = true ∧ ¬ inRCore r cp = true) := by
      ext r; simp [partyPad_core_iff, inR, inRB]
    have hfc : Finset.univ.filter (fun cq : Core => padOut k (.core cq) (.core cp)) =
        Finset.univ.filter (fun cq : Core => padOutCoreGenB cq cp = true) := by
      ext cq; simp [padOut_core_core_iff hne6]
    rw [hfP, hfc]
    simp only [padOut_extA_core_false hne6, padOut_extW_core_iff hne6,
      Finset.filter_false, Finset.card_empty, add_zero]
    have hext :
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 0 cp = true ∨ (0 : Fin 3).val = 1 ∧ cp = .r2 ∨ (0 : Fin 3).val = 2 ∧ cp = .r1)).card +
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 1 cp = true ∨ (1 : Fin 3).val = 1 ∧ cp = .r2 ∨ (1 : Fin 3).val = 2 ∧ cp = .r1)).card +
        (Finset.univ.filter (fun _ : Fin (k - 4) =>
          inTCore 2 cp = true ∨ (2 : Fin 3).val = 1 ∧ cp = .r2 ∨ (2 : Fin 3).val = 2 ∧ cp = .r1)).card =
        k - 4 := by
      cases cp <;> simp [inTCore]
    omega
  · -- extA r j
    simp only [padOut_core_extA_iff hne6]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr3 with rfl | rfl | rfl
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 0 j) ∧ ¬ inR s (.extA 0 j))).card = 3 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 0 j) ∧ ¬ inR s (.extA 0 j)) = Finset.univ := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_univ, Fintype.card_fin]
      have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 0 (coreMate c) = true ∨ (0 : Fin 3).val = 1 ∧ c = .t1 ∨ (0 : Fin 3).val = 2 ∧ c = .t2)).card = 2 := by
        decide
      rw [hP, hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_ne j]
      omega
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 1 j) ∧ ¬ inR s (.extA 1 j))).card = 1 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 1 j) ∧ ¬ inR s (.extA 1 j)) = {1} := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_singleton]
      have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 1 (coreMate c) = true ∨ (1 : Fin 3).val = 1 ∧ c = .t1 ∨ (1 : Fin 3).val = 2 ∧ c = .t2)).card = 4 := by
        decide
      rw [hP, hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_ne j]
      omega
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 2 j) ∧ ¬ inR s (.extA 2 j))).card = 1 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extA 2 j) ∧ ¬ inR s (.extA 2 j)) = {2} := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_singleton]
      have hc : (Finset.univ.filter (fun c : Core =>
          inTCore 2 (coreMate c) = true ∨ (2 : Fin 3).val = 1 ∧ c = .t1 ∨ (2 : Fin 3).val = 2 ∧ c = .t2)).card = 4 := by
        decide
      rw [hP, hc]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB, matePad,
        card_fin_ne j]
      omega
  · -- extW r j
    have hc : (Finset.univ.filter (fun c : Core => padOut k (.core c) (.extW r j))).card = 0 := by
      simp [padOut_core_extW_false hne6]
    rw [hc]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr3 with rfl | rfl | rfl
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 0 j) ∧ ¬ inR s (.extW 0 j))).card = 1 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 0 j) ∧ ¬ inR s (.extW 0 j)) = {0} := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_singleton]
      rw [hP]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB,
        card_shift3_col (by omega) j]
      omega
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 1 j) ∧ ¬ inR s (.extW 1 j))).card = 0 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 1 j) ∧ ¬ inR s (.extW 1 j)) = ∅ := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_empty]
      rw [hP]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB,
        card_shift3_col (by omega) j, card_fin_eq j]
      omega
    · have hP : (Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 2 j) ∧ ¬ inR s (.extW 2 j))).card = 0 := by
        have : Finset.univ.filter (fun s : Fin 3 => partyPad (k := k) s (.extW 2 j) ∧ ¬ inR s (.extW 2 j)) = ∅ := by
          ext s; fin_cases s <;> simp [partyPad, partyPadB, inTB, inR, inRB]
        rw [this, Finset.card_empty]
      rw [hP]
      simp [padOut, extraArc, if_neg hne6, trapArc, extraArcGen, extraArcGenB, inT, inTB,
        card_shift3_col (by omega) j, card_fin_eq j]
      omega

private theorem pad_bot_sum_card {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) (p : Pad k) :
    (Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p)).card +
    (Finset.univ.filter (fun y : V k =>
      (∃ q, y = .inr q ∧ padOut k q p) ∨
      (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p))).card = k := by
  have h1 : (Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p)).card =
      (Finset.univ.filter (fun r : Fin 3 => inT r p)).card := by
    rw [card_filter_V]
    simp only [reduceCtorEq, false_and, exists_false, Finset.filter_false, Finset.card_empty,
      add_zero, Sum.inl.injEq, exists_eq_left']
  have h2 : (Finset.univ.filter (fun y : V k =>
      (∃ q, y = .inr q ∧ padOut k q p) ∨
      (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p))).card =
      (Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p)).card +
      (Finset.univ.filter (fun q : Pad k => padOut k q p)).card := by
    rw [card_filter_V]
    simp only [reduceCtorEq, false_and, exists_false, or_false, false_or, Sum.inl.injEq,
      Sum.inr.injEq, exists_eq_left']
  have hparty_merge :
      (Finset.univ.filter (fun r : Fin 3 => inT r p)).card +
      (Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p)).card =
      (Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p)).card := by
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin 3 => inT r p))
        (Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      exact (Finset.mem_filter.mp hr2).2.2.2 (Finset.mem_filter.mp hr1).2
    have hu : Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p) =
        Finset.univ.filter (fun r : Fin 3 => inT r p) ∪
        Finset.univ.filter (fun r : Fin 3 => partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, hnR⟩
        by_cases hT : inT r p
        · exact Or.inl hT
        · exact Or.inr ⟨hp, hnR, hT⟩
      · rintro (hT | ⟨hp, hnR, _⟩)
        · exact ⟨inT_imp_partyPad hT, fun hR => inR_not_inT_same hR hT⟩
        · exact ⟨hp, hnR⟩
    rw [hu, Finset.card_union_of_disjoint hdisj]
  rw [h1, h2, ← add_assoc, hparty_merge, card_filter_Pad]
  rcases hk with rfl | hk6
  · exact pad_bot_sum_card_4 p
  · by_cases hk6eq : k = 6
    · subst hk6eq; exact pad_bot_sum_card_6 p
    · exact pad_bot_sum_card_ge7 hk6 hk6eq p

/-- `InterlockingTight.G k` is `2k`-regular for `k = 4` and every `k ≥ 6`. -/
theorem degree_eq {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) (x : V k) : (G k).degree x = 2 * k := by
  have hk4 : 4 ≤ k := by omega
  rw [← degree_eq_sum_bands (bands k) bands_pairwise_disjoint bands_cover x]
  rcases x with ⟨r, hr⟩ | p
  · have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨ht0, ht1, ht2⟩ := card_Tset hk4
    obtain ⟨hr0, hr1, hr2⟩ := card_Rset (k := k)
    rcases h3 with rfl | rfl | rfl
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, ht0, hr0, card_b0_bot_mid hk4]; omega
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, ht0, ht1, hr1]; omega
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, ht0, ht2, hr2]; omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    have htop := pad_top_card hk p
    have hbot := pad_bot_sum_card hk p
    omega

/-! ### Band-based preference profile and verification of the interlocking-trap hypotheses -/

/-- Deterministic preference profile on `InterlockingTight.G k`. -/
def profile (k : ℕ) : GraphProfile (G k) :=
  graphProfileOfBands (G k) toIdx toIdx_injective (bands k)
    bands_pairwise_disjoint bands_cover
    (fun z => degree_eq_sum_bands (bands k) bands_pairwise_disjoint bands_cover z)

private theorem rank_self_eq {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) (x : V k) :
    (profile k).rank x x = 2 * k + 1 := by
  rw [(profile k).rank_self x, degree_eq hk x]

private theorem profile_mem_band {k : ℕ} {x y : V k}
    {bs1 bs2 : List (Finset (V k))} {B : Finset (V k)}
    (heq : bands k x = bs1 ++ B :: bs2) (hy : y ∈ B) :
    1 + (bs1.map Finset.card).sum ≤ (profile k).rank x y ∧
    (profile k).rank x y < 1 + (bs1.map Finset.card).sum + B.card :=
  graphProfileOfBands_mem_band (G := G k) (idx := toIdx) (hidx := toIdx_injective)
    (bands := bands k) (hpw := bands_pairwise_disjoint) (hcover := bands_cover)
    (hsum := fun z => degree_eq_sum_bands (bands k) bands_pairwise_disjoint bands_cover z)
    heq hy

private theorem rank_mate_eq_one {k : ℕ} (p : Pad k) :
    (profile k).rank (.inr p) (.inr (matePad p)) = 1 := by
  have h := profile_mem_band (k := k) (x := .inr p) (y := .inr (matePad p))
    (bs1 := []) (B := {.inr (matePad p)})
    (bs2 := [Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p)),
      Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p),
      Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k q p) ∨
        (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p))])
    rfl (Finset.mem_singleton_self _)
  simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h
  omega

private theorem pad_rank_le_k_iff {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {p : Pad k} {y : V k}
    (hadj : (G k).Adj (.inr p) y) (hne : y ≠ .inr (matePad p)) :
    (profile k).rank (.inr p) y ≤ k ↔
      (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p) := by
  have hcov := (bands_cover (.inr p) y).mp hadj
  simp only [bands, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
  have hcard := pad_top_card hk p
  have hk4 : 4 ≤ k := by omega
  rcases hcov with rfl | h1 | h2 | h3
  · exact absurd rfl hne
  · have hb := profile_mem_band (k := k) (x := .inr p) (y := y)
      (bs1 := [{.inr (matePad p)}])
      (B := Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p)))
      (bs2 := [Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p),
        Finset.univ.filter (fun y : V k =>
          (∃ q, y = .inr q ∧ padOut k q p) ∨
          (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p))])
      rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero] at hb
    rw [hcard] at hb
    exact ⟨fun _ => h1, fun _ => by omega⟩
  · have hb := profile_mem_band (k := k) (x := .inr p) (y := y)
      (bs1 := [{.inr (matePad p)},
        Finset.univ.filter (fun y : V k =>
          (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p))])
      (B := Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p))
      (bs2 := [Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k q p) ∨
        (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p))])
      rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero] at hb
    rw [hcard] at hb
    constructor
    · intro hle; omega
    · rintro (⟨q, rfl, _⟩ | ⟨r, rfl, hR⟩)
      · obtain ⟨_, h, _⟩ := h2; cases h
      · obtain ⟨s, hs, hT⟩ := h2; cases hs; exact absurd hT (inR_not_inT_same hR)
  · have hb := profile_mem_band (k := k) (x := .inr p) (y := y)
      (bs1 := [{.inr (matePad p)},
        Finset.univ.filter (fun y : V k =>
          (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ r : Fin 3, y = .inl r ∧ inR r p)),
        Finset.univ.filter (fun y : V k => ∃ r : Fin 3, y = .inl r ∧ inT r p)])
      (B := Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k q p) ∨
        (∃ r : Fin 3, y = .inl r ∧ partyPad r p ∧ ¬ inR r p ∧ ¬ inT r p)))
      (bs2 := [])
      rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero] at hb
    rw [hcard] at hb
    constructor
    · intro hle; omega
    · rintro (⟨q, rfl, hpo⟩ | ⟨r, rfl, hR⟩)
      · rcases h3 with ⟨q', hq', hpo'⟩ | ⟨_, h, _⟩
        · cases hq'; exact absurd hpo' (padOut_asym hpo)
        · cases h
      · rcases h3 with ⟨_, h, _⟩ | ⟨s, hs, _, hnR, _⟩
        · cases h
        · cases hs; exact absurd hR hnR

private theorem pad_inT_rank_owner {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {r : Fin 3} {p : Pad k}
    (hp : inT r p) : (profile k).rank (.inr p) (b r) = k + 1 := by
  have hk4 : 4 ≤ k := by omega
  have hB2 : (Finset.univ.filter (fun y : V k => ∃ s : Fin 3, y = .inl s ∧ inT s p)) = {.inl r} := by
    ext y; rcases y with s | q
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_left',
        Finset.mem_singleton]
      exact ⟨fun hs => inT_disj hs hp, fun h => h ▸ hp⟩
    · simp
  have hb := profile_mem_band (k := k) (x := .inr p) (y := b r)
    (bs1 := [{.inr (matePad p)},
      Finset.univ.filter (fun y : V k =>
        (∃ q, y = .inr q ∧ padOut k p q) ∨ (∃ s : Fin 3, y = .inl s ∧ inR s p))])
    (B := Finset.univ.filter (fun y : V k => ∃ s : Fin 3, y = .inl s ∧ inT s p))
    (bs2 := [Finset.univ.filter (fun y : V k =>
      (∃ q, y = .inr q ∧ padOut k q p) ∨
      (∃ s : Fin 3, y = .inl s ∧ partyPad s p ∧ ¬ inR s p ∧ ¬ inT s p))])
    rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, rfl, hp⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.card_singleton, add_zero] at hb
  rw [pad_top_card hk p, hB2, Finset.card_singleton] at hb
  omega

/-- `InterlockingTight.G k` (`k = 4` or `k ≥ 6`) admits no `k`-stable matching on `profile k`. -/
theorem not_graphBound {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) : ¬ GraphBound (G k) k := by
  have hk4 : 4 ≤ k := by omega
  obtain ⟨ht0, ht1, ht2⟩ := card_Tset hk4
  obtain ⟨hr0, hr1, hr2⟩ := card_Rset (k := k)
  have hmid := card_b0_bot_mid hk4
  set p := profile k
  have hb_band : ∀ {x y : V k} {bs1 bs2 : List (Finset (V k))} {B : Finset (V k)},
      bands k x = bs1 ++ B :: bs2 → y ∈ B →
      1 + (bs1.map Finset.card).sum ≤ p.rank x y ∧
      p.rank x y < 1 + (bs1.map Finset.card).sum + B.card :=
    fun heq hy => profile_mem_band heq hy
  -- Exact ranks of key party edges for `b 0`, `b 1`, `b 2`.
  have hb0_b1 : p.rank (b 0) (b 1) = 1 := by
    have h := hb_band (x := b 0) (y := b 1) (bs1 := []) (B := {b 1})
      (bs2 := [Tset k 0, {.inr (.core .t1)}, {b 2},
        Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j)), Rset k 0])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb0_T0 : ∀ a ∈ Tset k 0, p.rank (b 0) a ≤ k - 1 := by
    intro a ha
    have h := hb_band (x := b 0) (y := a) (bs1 := [{b 1}]) (B := Tset k 0)
      (bs2 := [{.inr (.core .t1)}, {b 2},
        Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j)), Rset k 0])
      rfl ha
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht0] at h
    omega
  have hb0_b2 : p.rank (b 0) (b 2) = k + 1 := by
    have h := hb_band (x := b 0) (y := b 2)
      (bs1 := [{b 1}, Tset k 0, {.inr (.core .t1)}]) (B := {b 2})
      (bs2 := [Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j)), Rset k 0])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht0] at h
    omega
  have hb0_t2 : k + 2 ≤ p.rank (b 0) (.inr (.core .t2)) := by
    have h := hb_band (x := b 0) (y := .inr (.core .t2))
      (bs1 := [{b 1}, Tset k 0, {.inr (.core .t1)}, {b 2}])
      (B := Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j)))
      (bs2 := [Rset k 0])
      rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht0] at h
    omega
  have hb0_R0 : ∀ w ∈ Rset k 0, 2 * k - 1 ≤ p.rank (b 0) w := by
    intro w hw
    have h := hb_band (x := b 0) (y := w)
      (bs1 := [{b 1}, Tset k 0, {.inr (.core .t1)}, {b 2},
        Finset.univ.filter (fun x : V k => x = .inr (.core .t2) ∨ ∃ j, x = .inr (.extW 0 j))])
      (B := Rset k 0) (bs2 := []) rfl hw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      ht0, hmid] at h
    omega
  have hb1_b2 : p.rank (b 1) (b 2) = 1 := by
    have h := hb_band (x := b 1) (y := b 2) (bs1 := []) (B := {b 2})
      (bs2 := [Tset k 1, {b 0}, Tset k 0, Rset k 1]) rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb1_T1 : ∀ a ∈ Tset k 1, p.rank (b 1) a ≤ k := by
    intro a ha
    have h := hb_band (x := b 1) (y := a) (bs1 := [{b 2}]) (B := Tset k 1)
      (bs2 := [{b 0}, Tset k 0, Rset k 1]) rfl ha
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht1] at h
    omega
  have hb1_b0 : p.rank (b 1) (b 0) = k + 1 := by
    have h := hb_band (x := b 1) (y := b 0) (bs1 := [{b 2}, Tset k 1]) (B := {b 0})
      (bs2 := [Tset k 0, Rset k 1]) rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht1] at h
    omega
  have hb1_T0 : ∀ a ∈ Tset k 0, k + 2 ≤ p.rank (b 1) a := by
    intro a ha
    have h := hb_band (x := b 1) (y := a) (bs1 := [{b 2}, Tset k 1, {b 0}]) (B := Tset k 0)
      (bs2 := [Rset k 1]) rfl ha
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht1] at h
    omega
  have hb1_R1 : ∀ w ∈ Rset k 1, 2 * k ≤ p.rank (b 1) w := by
    intro w hw
    have h := hb_band (x := b 1) (y := w) (bs1 := [{b 2}, Tset k 1, {b 0}, Tset k 0])
      (B := Rset k 1) (bs2 := []) rfl hw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      ht1, ht0] at h
    omega
  have hb2_b0 : p.rank (b 2) (b 0) = 1 := by
    have h := hb_band (x := b 2) (y := b 0) (bs1 := []) (B := {b 0})
      (bs2 := [Tset k 2, {b 1}, Tset k 0, Rset k 2]) rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb2_T2 : ∀ a ∈ Tset k 2, p.rank (b 2) a ≤ k := by
    intro a ha
    have h := hb_band (x := b 2) (y := a) (bs1 := [{b 0}]) (B := Tset k 2)
      (bs2 := [{b 1}, Tset k 0, Rset k 2]) rfl ha
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht2] at h
    omega
  have hb2_b1 : p.rank (b 2) (b 1) = k + 1 := by
    have h := hb_band (x := b 2) (y := b 1) (bs1 := [{b 0}, Tset k 2]) (B := {b 1})
      (bs2 := [Tset k 0, Rset k 2]) rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton, ht2] at h
    omega
  have hb2_R2 : ∀ w ∈ Rset k 2, 2 * k ≤ p.rank (b 2) w := by
    intro w hw
    have h := hb_band (x := b 2) (y := w) (bs1 := [{b 0}, Tset k 2, {b 1}, Tset k 0])
      (B := Rset k 2) (bs2 := []) rfl hw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      ht2, ht0] at h
    omega
  refine not_graphBound_of_interlocking_traps (G k) p k b (fun _ _ h => Sum.inl.inj h)
    isPad mate (Tset k) (Rset k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hbb
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change (0 : Fin 3) ≠ 1; decide
    · change (1 : Fin 3) ≠ 2; decide
    · change (2 : Fin 3) ≠ 0; decide
  · -- hb1
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) (b 2); omega
    · change p.rank (b 1) (b 2) + k ≤ p.rank (b 1) (b 0); omega
    · change p.rank (b 2) (b 0) + k ≤ p.rank (b 2) (b 1); omega
  · -- hb2
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change p.rank (b 0) (b 2) + k ≤ p.rank (b 0) (b 0); rw [rank_self_eq hk]; omega
    · change p.rank (b 1) (b 0) + k ≤ p.rank (b 1) (b 1); rw [rank_self_eq hk]; omega
    · change p.rank (b 2) (b 1) + k ≤ p.rank (b 2) (b 2); rw [rank_self_eq hk]; omega
  · -- hbn
    intro _ y _; rcases y with s | _
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr trivial
  · -- hpn
    intro _ y _ _; rcases y with s | _
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr trivial
  · -- hpb
    intro x r hx; exact isPad_ne_b hx r
  · -- hm
    intro x hx
    rcases x with _ | q
    · exact False.elim hx
    · exact ⟨trivial, by simp [mate, matePad_invol], Or.inl rfl, rank_mate_eq_one q⟩
  · -- hself
    intro x _; rw [rank_self_eq hk]; omega
  · -- hT_pad
    intro r a ha
    have ha' := mem_Tset_iff.mp ha
    cases a with
    | inl _ => exact False.elim ha'
    | inr _ => trivial
  · -- hT_disj
    intro r s hrs
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := mem_Tset_iff.mp hx1
    have h2 := mem_Tset_iff.mp hx2
    cases x with
    | inl _ => exact h1
    | inr q => exact hrs (inT_disj h1 h2)
  · -- hR_sub
    intro r w hw
    have hw' := mem_Rset_iff.mp hw
    cases w with
    | inl _ => exact False.elim hw'
    | inr q => exact ⟨trivial, mem_Tset_iff.mpr (inR_mate_inT hw')⟩
  · -- hR_good
    intro r w hw
    have hw' := mem_Rset_iff.mp hw
    cases w with
    | inl _ => exact False.elim hw'
    | inr q =>
      have hadj : (G k).Adj (.inr q) (b r) := inR_imp_partyPad hw'
      refine ⟨hadj, (pad_rank_le_k_iff hk hadj (by intro h; cases h)).mpr (Or.inr ⟨r, rfl, hw'⟩)⟩
  · -- hR_low
    rintro ⟨r, hr⟩ w hw
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have := hb0_R0 w hw; change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) w; omega
    · have := hb1_R1 w hw; change p.rank (b 1) (b 2) + k ≤ p.rank (b 1) w; omega
    · have := hb2_R2 w hw; change p.rank (b 2) (b 0) + k ≤ p.rank (b 2) w; omega
  · -- hlow
    intro x y hx hadj hne hle
    rcases x with _ | qx
    · exact False.elim hx
    · rcases (pad_rank_le_k_iff hk hadj hne).mp hle with ⟨qy, rfl, hpo⟩ | ⟨r, rfl, hR⟩
      · left; refine ⟨trivial, ?_⟩
        by_contra hnot
        have hle' : p.rank (.inr qy) (.inr qx) ≤ k := by omega
        have hne' : (.inr qx : V k) ≠ .inr (matePad qy) := fun h =>
          hne (by cases h; simp [mate, matePad_invol])
        rcases (pad_rank_le_k_iff hk hadj.symm hne').mp hle' with ⟨qx', hqx', hpo'⟩ | ⟨_, h, _⟩
        · cases hqx'; exact padOut_asym hpo hpo'
        · cases h
      · right; exact ⟨r, rfl, mem_Rset_iff.mpr hR⟩
  · -- hT_block
    intro r w hw a ha
    have ha' := mem_Tset_iff.mp ha
    cases a with
    | inl _ => exact False.elim ha'
    | inr qa =>
      have ha_rank : p.rank (.inr qa) (b r) = k + 1 := pad_inT_rank_owner hk ha'
      have ha_self : p.rank (.inr qa) (.inr qa) = 2 * k + 1 := rank_self_eq hk (.inr qa)
      have hadj : (G k).Adj (b r) (.inr qa) := inT_imp_partyPad ha'
      have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases h3 with rfl | rfl | rfl
      · have h1 := hb0_T0 (.inr qa) ha; have h2 := hb0_R0 w hw
        exact ⟨hadj, by omega, by omega⟩
      · have h1 := hb1_T1 (.inr qa) ha; have h2 := hb1_R1 w hw
        exact ⟨hadj, by omega, by omega⟩
      · have h1 := hb2_T2 (.inr qa) ha; have h2 := hb2_R2 w hw
        exact ⟨hadj, by omega, by omega⟩
  · -- hT_closed
    intro r w hw a ha y hy hne hadj hle
    rcases y with _ | qy
    · exact False.elim hy
    · have ha' := mem_Tset_iff.mp ha
      cases a with
      | inl _ => exact False.elim ha'
      | inr qa =>
        have hne' : (.inr qa : V k) ≠ .inr (matePad qy) := fun h =>
          hne (by cases h; simp [mate, matePad_invol])
        have hpo : padOut k qy qa := by
          rcases (pad_rank_le_k_iff hk hadj hne').mp hle with ⟨qa', hqa', h⟩ | ⟨_, h, _⟩
          · cases hqa'; exact h
          · cases h
        have hta : trapArc qy qa := hpo.resolve_right (fun he => extraArc_not_inT he r ha')
        have hw' := mem_Rset_iff.mp hw
        have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
        rcases h3 with rfl | rfl | rfl
        · rcases hta with ⟨_, hmy, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
          · exact Or.inl (mem_Tset_iff.mpr hmy)
          · exact absurd (inT_disj ha' hq1) (by decide)
          · exact absurd (inT_disj ha' hq2) (by decide)
        · have hw_eq : w = .inr (.core .r1) := by
            cases w with
            | inl _ => exact False.elim hw'
            | inr qw => rcases qw with c | _ | _ <;>
                first | (cases c <;> simp [inR, inRB, inRCore] at hw' ⊢) | simp [inR, inRB] at hw'
          rcases hta with ⟨hq0, _⟩ | ⟨_, ⟨hmy, _⟩ | ⟨_, rfl⟩⟩ | ⟨hq2, _⟩
          · exact absurd (inT_disj ha' hq0) (by decide)
          · exact Or.inl (mem_Tset_iff.mpr hmy)
          · exact Or.inr (by rw [hw_eq]; rfl)
          · exact absurd (inT_disj ha' hq2) (by decide)
        · have hw_eq : w = .inr (.core .r2) := by
            cases w with
            | inl _ => exact False.elim hw'
            | inr qw => rcases qw with c | _ | _ <;>
                first | (cases c <;> simp [inR, inRB, inRCore] at hw' ⊢) | simp [inR, inRB] at hw'
          rcases hta with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨_, ⟨hmy, _⟩ | ⟨_, rfl⟩⟩
          · exact absurd (inT_disj ha' hq0) (by decide)
          · exact absurd (inT_disj ha' hq1) (by decide)
          · exact Or.inl (mem_Tset_iff.mpr hmy)
          · exact Or.inr (by rw [hw_eq]; rfl)
  · -- hT_no_hijack
    intro r a ha hadj
    have ha' := mem_Tset_iff.mp ha
    cases a with
    | inl _ => exact False.elim ha'
    | inr qa =>
      have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases h3 with rfl | rfl | rfl
      · -- r = 0: b 1 vs a ∈ T 0
        have hge := hb1_T0 (.inr qa) ha
        change p.rank (b 1) (b 2) + k ≤ p.rank (b 1) (.inr qa); omega
      · -- r = 1: b 2 has NO neighbors in T 1!
        have hadj' := (partyPad_two_iff qa).mp hadj
        rcases hadj' with h2 | h0 | hR2
        · exact absurd (inT_disj ha' h2) (by decide)
        · exact absurd (inT_disj ha' h0) (by decide)
        · rcases qa with c | _ | _ <;>
            first | (cases c <;> simp [inT, inTB, inTCore, inR, inRB, inRCore] at ha' hR2) | simp [inR, inRB] at hR2
      · -- r = 2: b 0 neighbors in T 2 are only `t2` and `r0b ∈ R 0`!
        have hadj' := (partyPad_zero_iff qa).mp hadj
        change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) (.inr qa)
        rcases hadj' with h0 | rfl | rfl | ⟨j, rfl⟩ | hR0
        · exact absurd (inT_disj ha' h0) (by decide)
        · simp [inT, inTB, inTCore] at ha'
        · omega
        · simp [inT, inTB] at ha'
        · have hge := hb0_R0 (.inr qa) (mem_Rset_iff.mpr hR0)
          omega

/-- Exact threshold equality: `graphThreshold (InterlockingTight.G k) = k + 1` for `k = 4` and
every `k ≥ 6`. -/
theorem graphThreshold_eq {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) : graphThreshold (G k) = k + 1 :=
  graphThreshold_eq_of_traps (G k) (fun v => le_of_eq (degree_eq hk v)) (not_graphBound hk)

end InterlockingTight

/-- For `k = 4` and every `k ≥ 6`, there is a `2k`-regular graph on `6k - 11` vertices with
threshold `k + 1`. -/
theorem exists_regular_card_six_mul_sub_eleven {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 6 * k - 11 ∧ (∀ v, G.degree v = 2 * k) ∧ graphThreshold G = k + 1 :=
  ⟨InterlockingTight.V k, inferInstance, inferInstance, InterlockingTight.G k, inferInstance,
    InterlockingTight.card_V (by omega), InterlockingTight.degree_eq hk,
    InterlockingTight.graphThreshold_eq hk⟩

/-- At `k = 4`, there is an `8`-regular `13`-vertex graph with threshold `5` (`f(4) ≤ 13`). -/
theorem exists_eight_regular_thirteen_threshold_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 13 ∧ (∀ v, G.degree v = 8) ∧ graphThreshold G = 5 := by
  simpa using exists_regular_card_six_mul_sub_eleven (k := 4) (Or.inl rfl)

end Roommates
