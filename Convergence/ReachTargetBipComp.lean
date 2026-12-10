import Convergence.ReachTargetBipBit

/-!
# Bipartite `k`-Stability Target Reachability: Completeness (`Φ.eval = true → CoreReachable`)

Defines suffix QBF evaluation `evalSuffix Φ i a` bridged to `QBF.eval Φ`, and proves
`core_complete : Φ.eval = true → QReach Φ (startCore Φ) (targetCore Φ)` by structural
induction over clauses and quantifier levels using the bit, lock, bar, and top macros.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates.Convergence.ReachQBF

-- Section 1: Suffix QBF Evaluation (`evalSuffix`) Bridged to `QBF.eval`

/-- Evaluate the last `k` quantifiers of `qs` starting from partial assignment `a`. -/
def evalPrefixFrom (qs : List Quant) (f : (Fin qs.length → Bool) → Bool) :
    (k : ℕ) → (Fin qs.length → Bool) → Bool
  | 0, a => f a
  | k + 1, a =>
      if h : qs.length - (k + 1) < qs.length then
        let i : Fin qs.length := ⟨qs.length - (k + 1), h⟩
        match qs[i] with
        | .all => evalPrefixFrom qs f k (Function.update a i false) &&
                  evalPrefixFrom qs f k (Function.update a i true)
        | .ex  => evalPrefixFrom qs f k (Function.update a i false) ||
                  evalPrefixFrom qs f k (Function.update a i true)
      else f a

private theorem evalPrefixFrom_cons_shift (q : Quant) (qs : List Quant)
    (f : (Fin (q :: qs).length → Bool) → Bool) (b : Bool) :
    ∀ (k : ℕ), k ≤ qs.length → ∀ (a : Fin (q :: qs).length → Bool),
      a ⟨0, Nat.zero_lt_succ _⟩ = b →
      evalPrefixFrom (q :: qs) f k a =
        evalPrefixFrom qs (fun a' => f (Fin.cases b a')) k (fun j => a j.succ) := by
  intro k
  induction k with
  | zero =>
      intro _ a ha0
      simp only [evalPrefixFrom]
      congr 1; funext j
      refine Fin.cases ?_ ?_ j
      · exact ha0
      · intro _; rfl
  | succ k ih =>
      intro hk a ha0
      have hlt1 : (q :: qs).length - (k + 1) < (q :: qs).length := by simp; omega
      have hlt2 : qs.length - (k + 1) < qs.length := by omega
      simp only [evalPrefixFrom, hlt1, hlt2, ↓reduceDIte]
      have hidx_eq : (⟨(q :: qs).length - (k + 1), hlt1⟩ : Fin (q :: qs).length) =
          (⟨qs.length - (k + 1), hlt2⟩ : Fin qs.length).succ := by
        ext; simp; omega
      have hq_eq : (q :: qs)[(⟨(q :: qs).length - (k + 1), hlt1⟩ : Fin (q :: qs).length)] =
          qs[(⟨qs.length - (k + 1), hlt2⟩ : Fin qs.length)] := by
        simp only [Fin.getElem_fin]
        have hv : (q :: qs).length - (k + 1) = (qs.length - (k + 1)) + 1 := by simp; omega
        simp only [hv, List.getElem_cons_succ]
      rw [hq_eq]
      have hupd : ∀ (val : Bool),
          evalPrefixFrom (q :: qs) f k
            (Function.update a ⟨(q :: qs).length - (k + 1), hlt1⟩ val) =
          evalPrefixFrom qs (fun a' => f (Fin.cases b a')) k
            (Function.update (fun j => a j.succ) ⟨qs.length - (k + 1), hlt2⟩ val) := by
        intro val
        have ha0' : Function.update a ⟨(q :: qs).length - (k + 1), hlt1⟩ val
            ⟨0, Nat.zero_lt_succ _⟩ = b := by
          have hne0 : (⟨0, Nat.zero_lt_succ qs.length⟩ : Fin (q :: qs).length) ≠
              ⟨(q :: qs).length - (k + 1), hlt1⟩ := by
            rw [hidx_eq]; exact (Fin.succ_ne_zero _).symm
          rw [Function.update_of_ne hne0, ha0]
        rw [ih (by omega) _ ha0']
        congr 1; funext j
        by_cases hj : j = ⟨qs.length - (k + 1), hlt2⟩
        · rw [hj, ← hidx_eq]; simp
        · have hsne : j.succ ≠ ⟨(q :: qs).length - (k + 1), hlt1⟩ := by
            rw [hidx_eq]; exact fun h => hj (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hsne, Function.update_of_ne hj]
      cases qs[(⟨qs.length - (k + 1), hlt2⟩ : Fin qs.length)] <;> simp only [hupd]

theorem evalPrefixFrom_full (qs : List Quant) (f : (Fin qs.length → Bool) → Bool)
    (a : Fin qs.length → Bool) :
    evalPrefixFrom qs f qs.length a = evalPrefix qs f := by
  induction qs with
  | nil =>
      change f a = f Fin.elim0
      congr 1; funext i; exact Fin.elim0 i
  | cons q qs ih =>
      have hstep : ∀ (val : Bool),
          evalPrefixFrom (q :: qs) f qs.length
            (Function.update a ⟨0, Nat.zero_lt_succ qs.length⟩ val) =
          evalPrefix qs (fun a' => f (Fin.cases val a')) := by
        intro val
        have hv0 : Function.update a ⟨0, Nat.zero_lt_succ qs.length⟩ val
            ⟨0, Nat.zero_lt_succ qs.length⟩ = val := by simp
        rw [evalPrefixFrom_cons_shift q qs f val qs.length le_rfl _ hv0]
        exact ih _ _
      change evalPrefixFrom (q :: qs) f (qs.length + 1) a = evalPrefix (q :: qs) f
      unfold evalPrefixFrom
      have hlt : (q :: qs).length - (qs.length + 1) < (q :: qs).length := by simp
      rw [dif_pos hlt]
      have hidx0 : (⟨(q :: qs).length - (qs.length + 1), hlt⟩ : Fin (q :: qs).length) =
          ⟨0, Nat.zero_lt_succ qs.length⟩ := by ext; simp
      have hq0 : (q :: qs)[(⟨0, Nat.zero_lt_succ qs.length⟩ : Fin (q :: qs).length)] = q := rfl
      simp only [hidx0, hq0]
      cases q <;> simp only [hstep, evalPrefix]

/-- Evaluate the suffix of `Φ` from quantifier index `i` onward under partial assignment `a`. -/
def evalSuffix (Φ : QBF) (i : ℕ) (a : Fin Φ.qprefix.length → Bool) : Bool :=
  evalPrefixFrom Φ.qprefix (fun a' => evalMatrix a' Φ.clauses) (Φ.qprefix.length - i) a

theorem evalSuffix_zero (Φ : QBF) (a : Fin Φ.qprefix.length → Bool) :
    evalSuffix Φ 0 a = Φ.eval := by
  simp [evalSuffix, QBF.eval, evalPrefixFrom_full]

theorem evalSuffix_end (Φ : QBF) {i : ℕ} (hi : Φ.qprefix.length ≤ i)
    (a : Fin Φ.qprefix.length → Bool) :
    evalSuffix Φ i a = evalMatrix a Φ.clauses := by
  have hsub : Φ.qprefix.length - i = 0 := Nat.sub_eq_zero_of_le hi
  simp [evalSuffix, hsub, evalPrefixFrom]

theorem evalSuffix_step (Φ : QBF) {i : ℕ} (hi : i < Φ.qprefix.length)
    (a : Fin Φ.qprefix.length → Bool) :
    evalSuffix Φ i a =
      match Φ.qprefix[i] with
      | .all => evalSuffix Φ (i + 1) (Function.update a ⟨i, hi⟩ false) &&
                evalSuffix Φ (i + 1) (Function.update a ⟨i, hi⟩ true)
      | .ex  => evalSuffix Φ (i + 1) (Function.update a ⟨i, hi⟩ false) ||
                evalSuffix Φ (i + 1) (Function.update a ⟨i, hi⟩ true) := by
  have hsub : Φ.qprefix.length - i = (Φ.qprefix.length - (i + 1)) + 1 := by omega
  have hi_eq : Φ.qprefix.length - ((Φ.qprefix.length - (i + 1)) + 1) = i := by omega
  unfold evalSuffix
  rw [hsub]
  simp only [evalPrefixFrom, hi_eq, hi, ↓reduceDIte]
  rfl

theorem evalSuffix_congr (Φ : QBF) :
    ∀ (d : ℕ) (i : ℕ), Φ.qprefix.length - i = d →
      ∀ (a₁ a₂ : Fin Φ.qprefix.length → Bool),
        (∀ j : Fin Φ.qprefix.length, j.val < i → a₁ j = a₂ j) →
        evalSuffix Φ i a₁ = evalSuffix Φ i a₂ := by
  intro d
  induction d with
  | zero =>
      intro i hi a₁ a₂ hcongr
      have hge : Φ.qprefix.length ≤ i := by omega
      rw [evalSuffix_end Φ hge, evalSuffix_end Φ hge]
      have ha : a₁ = a₂ := funext fun j => hcongr j (by omega)
      rw [ha]
  | succ d ih =>
      intro i hi a₁ a₂ hcongr
      have hlt : i < Φ.qprefix.length := by omega
      rw [evalSuffix_step Φ hlt a₁, evalSuffix_step Φ hlt a₂]
      have hbranch : ∀ val : Bool,
          evalSuffix Φ (i + 1) (Function.update a₁ ⟨i, hlt⟩ val) =
          evalSuffix Φ (i + 1) (Function.update a₂ ⟨i, hlt⟩ val) := by
        intro val
        refine ih (i + 1) (by omega) _ _ fun j hj => ?_
        by_cases hji : j = ⟨i, hlt⟩
        · subst hji; simp
        · have hjlt : j.val < i := by
            have : j.val ≠ i := fun h => hji (Fin.ext h)
            omega
          simp [Function.update_of_ne hji, hcongr j hjlt]
      cases Φ.qprefix[i] <;> simp only [hbranch]

-- Section 2: Environment Lift & Wire/Bit Hop Helpers

/-- Lift a variable assignment `a : Fin n → Bool` to a full bit assignment (all locks & `bar` false). -/
def envOf (Φ : QBF) (a : Fin Φ.qprefix.length → Bool) : BitId Φ → Bool
  | .var v => a v
  | .lkE _ => false
  | .lkC _ => false
  | .bar   => false

theorem envOf_allFalse (Φ : QBF) : envOf Φ (fun _ => false) = fun _ => false := by
  funext b; cases b <;> rfl

theorem envOf_update (Φ : QBF) (a : Fin Φ.qprefix.length → Bool)
    (v : Fin Φ.qprefix.length) (val : Bool) :
    Function.update (envOf Φ a) (.var v) val = envOf Φ (Function.update a v val) := by
  funext b
  cases b with
  | var v' =>
      by_cases h : v' = v
      · subst h; simp [envOf]
      · simp [envOf, h]
  | lkE _ | lkC _ | bar => simp [envOf]

/-- Convenience shorthand: base matching under `envOf Φ a` with wire `w` unpaired. -/
abbrev atWire (Φ : QBF) (a : Fin Φ.qprefix.length → Bool) (w : WireId Φ) : QCore Φ → QCore Φ :=
  unpair (baseMatch Φ (envOf Φ a)) (.wire w false) (.wire w true)

/-- Two-step hop from wire `w₁` to wire `w₂` along any `w₁ → w₂` edge. -/
theorem wire_hop {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) {w₁ w₂ : WireId Φ}
    (hne : w₁ ≠ w₂) (he : .wire w₂ false ∈ wireOut Φ w₁) :
    QReach Φ (atWire Φ a w₁) (atWire Φ a w₂) :=
  pair_hop (baseMatch_involutive Φ (envOf Φ a))
    (by simp [qL]) (by simp [qL]) (by simp [qL, he])
    (by simp [baseMatch]) (by simp [baseMatch]) (by simp [hne])
    (by simp [qL]) (by simp [qH])

/-- Two-step hop from wire `w` into bit `b`'s entry `(goB, goA)`. -/
theorem wire_to_bit {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) {w : WireId Φ} {b : BitId Φ}
    (he : .bit b .goB ∈ wireOut Φ w) :
    QReach Φ (atWire Φ a w) (unpair (baseMatch Φ (envOf Φ a)) (.bit b .goB) (.bit b .goA)) :=
  pair_hop (baseMatch_involutive Φ (envOf Φ a))
    (by simp [qL]) (by simp [qL]) (by simp [qL, he])
    (by simp [baseMatch]) (by simp [baseMatch, bitVal]) (by simp)
    (by simp [qL]) (by simp [qH])

/-- Two-step hop from bit `b`'s `(bo1, ao1)` exit to wire `w`. -/
theorem bit_ao1_to_wire {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) {b : BitId Φ} {w : WireId Φ}
    (hb : envOf Φ a b = false) (he : .wire w false ∈ bitAo1Out Φ b) :
    QReach Φ (unpair (baseMatch Φ (envOf Φ a)) (.bit b .bo1) (.bit b .ao1)) (atWire Φ a w) :=
  pair_hop (baseMatch_involutive Φ (envOf Φ a))
    (by simp [qL]) (by simp [qL]) (by simp [qL, he])
    (by simp [baseMatch, hb, bitVal]) (by simp [baseMatch]) (by simp)
    (by simp [qL]) (by
      rintro ⟨_, _, _, h0⟩
      simp only [qL, idxOfDec] at h0
      simp at h0)

/-- Two-step hop from bit `b`'s `(bo0, ao0)` exit via `(retB, retA)` to wire `w`. -/
theorem bit_ao0_to_wire {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) {b : BitId Φ} {w : WireId Φ}
    (hb : envOf Φ a b = true) (he : .wire w false ∈ bitRetOut Φ b) :
    QReach Φ (unpair (baseMatch Φ (envOf Φ a)) (.bit b .bo0) (.bit b .ao0)) (atWire Φ a w) := by
  have h1 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit b .bo0) (.bit b .ao0))
      (unpair (baseMatch Φ (envOf Φ a)) (.bit b .retB) (.bit b .retA)) :=
    pair_hop (baseMatch_involutive Φ (envOf Φ a))
      (by simp [qL]) (by simp [qL]) (by simp [qL])
      (by simp [baseMatch, hb, bitVal]) (by simp [baseMatch, bitVal]) (by simp)
      (by simp [qH]) (by simp [qL, idxOfDec])
  have h2 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit b .retB) (.bit b .retA))
      (atWire Φ a w) :=
    pair_hop (baseMatch_involutive Φ (envOf Φ a))
      (by simp [qL]) (by simp [qL]) (by simp [qL, he])
      (by simp [baseMatch, bitVal]) (by simp [baseMatch]) (by simp)
      (by simp [qL]) (by simp [qH])
  exact qReach_trans h1 h2

-- Section 3: Clause Chain and Quantifier Suffix Completeness

private theorem sp_walk {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) (c : Fin Φ.clauses.length) :
    ∀ (k : ℕ) (hk : k < Φ.clauses[c].length),
      QReach Φ (atWire Φ a (.sp ⟨c, ⟨0, by omega⟩⟩)) (atWire Φ a (.sp ⟨c, ⟨k, hk⟩⟩)) := by
  intro k
  induction k with
  | zero => intro _; exact qReach_refl _ _
  | succ k ih =>
      intro hk
      have hk0 : k < Φ.clauses[c].length := by omega
      refine qReach_trans (ih hk0) (wire_hop a (by simp) ?_)
      have hk' : k + 1 < Φ.clauses[c.val].length := hk
      simp [wireOut, hk']

private theorem mg_walk {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) (c : Fin Φ.clauses.length) :
    ∀ (k : ℕ) (hk : k < Φ.clauses[c].length),
      QReach Φ (atWire Φ a (.mg ⟨c, ⟨k, hk⟩⟩)) (atWire Φ a (.mg ⟨c, ⟨0, by omega⟩⟩)) := by
  intro k
  induction k with
  | zero => intro _; exact qReach_refl _ _
  | succ k ih =>
      intro hk
      have hk0 : k < Φ.clauses[c].length := by omega
      have hstep : QReach Φ (atWire Φ a (.mg ⟨c, ⟨k + 1, hk⟩⟩)) (atWire Φ a (.mg ⟨c, ⟨k, hk0⟩⟩)) := by
        refine wire_hop a (by simp) ?_
        simp [wireOut]
      exact qReach_trans hstep (ih hk0)

/-- Completeness for one satisfied clause `c`: `cl c →* cl (c + 1)`. -/
theorem comp_clause {Φ : QBF} (a : Fin Φ.qprefix.length → Bool) (c : Fin Φ.clauses.length)
    (hsat : evalClause a Φ.clauses[c] = true) :
    QReach Φ (atWire Φ a (.cl c.castSucc)) (atWire Φ a (.cl c.succ)) := by
  have ⟨lit, hlit_mem, hlit_val⟩ := List.any_eq_true.mp hsat
  have ⟨l, hl_lt, hl_eq⟩ := List.mem_iff_getElem.mp hlit_mem
  have hl_pos : 0 < Φ.clauses[c].length := by omega
  have hl_pos' : 0 < Φ.clauses[c.val].length := hl_pos
  let q0 : LitId Φ := ⟨c, ⟨0, hl_pos⟩⟩
  let ql : LitId Φ := ⟨c, ⟨l, hl_lt⟩⟩
  have h1 : QReach Φ (atWire Φ a (.cl c.castSucc)) (atWire Φ a (.sp q0)) :=
    wire_hop a (by simp) (by simp [wireOut, c.isLt, hl_pos', q0])
  have h2 : QReach Φ (atWire Φ a (.sp q0)) (atWire Φ a (.sp ql)) := sp_walk a c l hl_lt
  have h3 : QReach Φ (atWire Φ a (.sp ql))
      (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkC ql) .goB) (.bit (.lkC ql) .goA)) :=
    wire_to_bit a (by simp [wireOut]; split_ifs <;> simp)
  have hlit_eq : a (Φ.clauses[c][l]'hl_lt).1 = (Φ.clauses[c][l]'hl_lt).2 := by
    rw [hl_eq]; exact beq_iff_eq.mp hlit_val
  have h4 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkC ql) .goB) (.bit (.lkC ql) .goA))
      (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkC ql) .bo1) (.bit (.lkC ql) .ao1)) :=
    lock_read (envOf Φ a) (Sum.inr ql) rfl rfl (by simpa [envOf, lockVar, lockPol, ql] using hlit_eq)
  have h5 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkC ql) .bo1) (.bit (.lkC ql) .ao1))
      (atWire Φ a (.mg ql)) :=
    bit_ao1_to_wire a rfl (by simp [bitAo1Out])
  have h6 : QReach Φ (atWire Φ a (.mg ql)) (atWire Φ a (.mg q0)) := mg_walk a c l hl_lt
  have h7 : QReach Φ (atWire Φ a (.mg q0)) (atWire Φ a (.cl c.succ)) :=
    wire_hop a (by simp) (by simp [wireOut, q0])
  exact qReach_trans h1 (qReach_trans h2 (qReach_trans h3
    (qReach_trans h4 (qReach_trans h5 (qReach_trans h6 h7)))))

/-- Completeness for the full clause chain + `bar`: if `evalMatrix a Φ.clauses = true`,
then `ent n →* pas n`. -/
theorem comp_matrix {Φ : QBF} (a : Fin Φ.qprefix.length → Bool)
    (hmat : evalMatrix a Φ.clauses = true) :
    QReach Φ (atWire Φ a (.ent (Fin.last _))) (atWire Φ a (.pas (Fin.last _))) := by
  have h1 : QReach Φ (atWire Φ a (.ent (Fin.last _))) (atWire Φ a (.cl 0)) :=
    wire_hop a (by simp) (by simp [wireOut])
  have hcl : ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      QReach Φ (atWire Φ a (.cl 0)) (atWire Φ a (.cl ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact qReach_refl _ _
    | succ k ih =>
        intro hk
        have hlt : k < Φ.clauses.length := by omega
        have hsat : evalClause a Φ.clauses[k] = true :=
          List.all_eq_true.mp hmat _ (List.getElem_mem hlt)
        exact qReach_trans (ih (by omega)) (comp_clause a ⟨k, hlt⟩ hsat)
  have h2 : QReach Φ (atWire Φ a (.cl 0)) (atWire Φ a (.cl (Fin.last _))) :=
    hcl Φ.clauses.length le_rfl
  have h3 : QReach Φ (atWire Φ a (.cl (Fin.last _)))
      (unpair (baseMatch Φ (envOf Φ a)) (.bit .bar .goB) (.bit .bar .goA)) :=
    wire_to_bit a (by simp [wireOut])
  have h4 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit .bar .goB) (.bit .bar .goA))
      (unpair (baseMatch Φ (envOf Φ a)) (.bit .bar .bo1) (.bit .bar .ao1)) :=
    bar_pass (envOf Φ a) rfl
  have h5 : QReach Φ
      (unpair (baseMatch Φ (envOf Φ a)) (.bit .bar .bo1) (.bit .bar .ao1))
      (atWire Φ a (.pas (Fin.last _))) :=
    bit_ao1_to_wire a rfl (by simp [bitAo1Out])
  exact qReach_trans h1 (qReach_trans h2 (qReach_trans h3 (qReach_trans h4 h5)))

/-- Completeness for the quantifier suffix from `i` onward: if all variables `≥ i` are `false`
and `evalSuffix Φ i a = true`, then `ent i →* pas i` preserving `a`. -/
theorem comp_suffix (Φ : QBF) :
    ∀ (d : ℕ) (i : ℕ) (hi : i ≤ Φ.qprefix.length), Φ.qprefix.length - i = d →
      ∀ (a : Fin Φ.qprefix.length → Bool),
        (∀ j : Fin Φ.qprefix.length, i ≤ j.val → a j = false) →
        evalSuffix Φ i a = true →
        QReach Φ (atWire Φ a (.ent ⟨i, by omega⟩)) (atWire Φ a (.pas ⟨i, by omega⟩)) := by
  intro d
  induction d with
  | zero =>
      intro i hi hd a _ heval
      have hEq : i = Φ.qprefix.length := by omega
      subst hEq
      rw [evalSuffix_end Φ le_rfl] at heval
      exact comp_matrix a heval
  | succ d ih =>
      intro i hi hd a hzero heval
      have hlt : i < Φ.qprefix.length := by omega
      let v : Fin Φ.qprefix.length := ⟨i, hlt⟩
      have hav : a v = false := hzero v le_rfl
      have hupdF : Function.update a v false = a := by
        funext j; by_cases h : j = v
        · subst h; simp [hav]
        · simp [h]
      let a1 := Function.update a v true
      have ha1_zero : ∀ j : Fin Φ.qprefix.length, i + 1 ≤ j.val → a1 j = false := by
        intro j hj
        have hne : j ≠ v := fun h => by rw [h] at hj; exact absurd hj (by simp [v])
        simp [a1, Function.update_of_ne hne, hzero j (by omega)]
      have hupd_back : Function.update a1 v false = a := by
        funext j; by_cases h : j = v
        · subst h; simp [hav]
        · simp [a1, h]
      rw [evalSuffix_step Φ hlt a, hupdF] at heval
      cases hq : Φ.qprefix[i]
      · -- Universal quantifier `∀`
        rw [hq] at heval
        have ⟨he0, he1⟩ := Bool.and_eq_true _ _ |>.mp heval
        have h_ent : QReach Φ (atWire Φ a (.ent ⟨i, by omega⟩))
            (atWire Φ a (.ent ⟨i + 1, by omega⟩)) :=
          wire_hop a (by simp [Fin.ext_iff]) (by simp [wireOut, hlt, hq])
        have h_sub0 := ih (i + 1) (by omega) (by omega) a
          (fun j hj => hzero j (by omega)) he0
        have h_to_var1 : QReach Φ (atWire Φ a (.pas ⟨i + 1, by omega⟩))
            (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .goB) (.bit (.var v) .goA)) :=
          wire_to_bit a (by simp [wireOut, hq, v])
        have h_flip01 : QReach Φ
            (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .goB) (.bit (.var v) .goA))
            (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .bo0) (.bit (.var v) .ao0)) := by
          have := bit_flip_go (envOf Φ a) (.var v) false (by simp [envOf, hav])
          simpa [envOf_update, a1] using this
        have h_ret : QReach Φ
            (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .bo0) (.bit (.var v) .ao0))
            (atWire Φ a1 (.ent ⟨i + 1, by omega⟩)) :=
          bit_ao0_to_wire a1 (by simp [envOf, a1]) (by simp [bitRetOut, v])
        have h_sub1 := ih (i + 1) (by omega) (by omega) a1 ha1_zero he1
        have h_to_var2 : QReach Φ (atWire Φ a1 (.pas ⟨i + 1, by omega⟩))
            (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .goB) (.bit (.var v) .goA)) :=
          wire_to_bit a1 (by simp [wireOut, hq, v])
        have h_flip10 : QReach Φ
            (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .goB) (.bit (.var v) .goA))
            (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .bo1) (.bit (.var v) .ao1)) := by
          have := bit_flip_go (envOf Φ a1) (.var v) true (by simp [envOf, a1])
          simpa [envOf_update, hupd_back] using this
        have h_out : QReach Φ
            (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .bo1) (.bit (.var v) .ao1))
            (atWire Φ a (.pas ⟨i, by omega⟩)) :=
          bit_ao1_to_wire a (by simp [envOf, hav]) (by simp [bitAo1Out, v])
        exact qReach_trans h_ent (qReach_trans h_sub0 (qReach_trans h_to_var1
          (qReach_trans h_flip01 (qReach_trans h_ret (qReach_trans h_sub1
            (qReach_trans h_to_var2 (qReach_trans h_flip10 h_out)))))))
      · -- Existential quantifier `∃`
        rw [hq] at heval
        rcases Bool.or_eq_true _ _ |>.mp heval with he0 | he1
        · -- Witness `false`: keep `v = false`, pass through `lkE v` on return
          have h_ent : QReach Φ (atWire Φ a (.ent ⟨i, by omega⟩))
              (atWire Φ a (.ent ⟨i + 1, by omega⟩)) :=
            wire_hop a (by simp [Fin.ext_iff]) (by simp [wireOut, hlt, hq])
          have h_sub0 := ih (i + 1) (by omega) (by omega) a
            (fun j hj => hzero j (by omega)) he0
          have h_to_lk : QReach Φ (atWire Φ a (.pas ⟨i + 1, by omega⟩))
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkE v) .goB) (.bit (.lkE v) .goA)) :=
            wire_to_bit a (by simp [wireOut, hq, v])
          have h_lk : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkE v) .goB) (.bit (.lkE v) .goA))
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkE v) .bo1) (.bit (.lkE v) .ao1)) :=
            lock_read (envOf Φ a) (Sum.inl v) (by simp [lockActive, hq, v]) rfl
              (by simp [envOf, lockVar, lockPol, hav])
          have h_out : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.lkE v) .bo1) (.bit (.lkE v) .ao1))
              (atWire Φ a (.pas ⟨i, by omega⟩)) :=
            bit_ao1_to_wire a rfl (by simp [bitAo1Out, hq, v])
          exact qReach_trans h_ent (qReach_trans h_sub0
            (qReach_trans h_to_lk (qReach_trans h_lk h_out)))
        · -- Witness `true`: flip `v` to `true`, recurse, flip `v` back to `false`
          have h_to_var1 : QReach Φ (atWire Φ a (.ent ⟨i, by omega⟩))
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .goB) (.bit (.var v) .goA)) :=
            wire_to_bit a (by simp [wireOut, hlt, hq, v])
          have h_flip01 : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .goB) (.bit (.var v) .goA))
              (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .bo0) (.bit (.var v) .ao0)) := by
            have := bit_flip_go (envOf Φ a) (.var v) false (by simp [envOf, hav])
            simpa [envOf_update, a1] using this
          have h_ret : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .bo0) (.bit (.var v) .ao0))
              (atWire Φ a1 (.ent ⟨i + 1, by omega⟩)) :=
            bit_ao0_to_wire a1 (by simp [envOf, a1]) (by simp [bitRetOut, v])
          have h_sub1 := ih (i + 1) (by omega) (by omega) a1 ha1_zero he1
          have h_to_var2 : QReach Φ (atWire Φ a1 (.pas ⟨i + 1, by omega⟩))
              (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .goB) (.bit (.var v) .goA)) :=
            wire_to_bit a1 (by simp [wireOut, hq, v])
          have h_flip10 : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a1)) (.bit (.var v) .goB) (.bit (.var v) .goA))
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .bo1) (.bit (.var v) .ao1)) := by
            have := bit_flip_go (envOf Φ a1) (.var v) true (by simp [envOf, a1])
            simpa [envOf_update, hupd_back] using this
          have h_out : QReach Φ
              (unpair (baseMatch Φ (envOf Φ a)) (.bit (.var v) .bo1) (.bit (.var v) .ao1))
              (atWire Φ a (.pas ⟨i, by omega⟩)) :=
            bit_ao1_to_wire a (by simp [envOf, hav]) (by simp [bitAo1Out, v])
          exact qReach_trans h_to_var1 (qReach_trans h_flip01 (qReach_trans h_ret
            (qReach_trans h_sub1 (qReach_trans h_to_var2 (qReach_trans h_flip10 h_out)))))

/-- Main core completeness theorem: every true `QBF` reaches `targetCore Φ` from `startCore Φ`. -/
theorem core_complete (Φ : QBF) (htrue : Φ.eval = true) :
    QReach Φ (startCore Φ) (targetCore Φ) := by
  have h1 := comp_suffix Φ Φ.qprefix.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    (fun _ => false) (fun _ _ => rfl) (by rw [evalSuffix_zero]; exact htrue)
  rw [startCore_eq_unpair_baseMatch, ← envOf_allFalse Φ]
  exact qReach_trans h1 (by dsimp only [atWire]; rw [envOf_allFalse]; exact top_finish Φ)

end Roommates.Convergence.ReachTargetBip
