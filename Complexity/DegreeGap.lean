import Complexity.DegreeRestrictions
import RoommatesGraph.HighDegSharp
import Mathlib.Tactic.FinCases

/-!
# Zero-Loss `(Δ + 2)/4` Inapproximability Gap at Maximum Degree `Δ = 2k`

For every fixed integer `k ≥ 2` and every 3-SAT formula `φ` (`m = φ.clauses.length`), this file
proves a zero-loss `(2` vs `k` vs `k + 1)` gap on the triangle-free, 3-colorable acceptability
graph `triFreeGraph φ k` (`Δ ≤ 2k`) and strict profile `triFreeProfile φ hk` on
`|V| ≤ 35m(1 + (2k - 2)(6k - 6))` vertices imported from `Complexity.DegreeRestrictions`:
* **YES (`φ.Satisfiable`)**: `triFreeProfile φ hk` admits a **2-stable** matching (`K(I) ≤ 2`,
  `sat_imp_exists_is2Stable_deg2kGap`), using a new 1-stable internal matching `bipPartner2` on each
  bipartite blocker `B_k` (necessary because the private `bipPartner` of `DegreeRestrictions.lean`
  is not 2-stable for `k ≥ 3`) together with the 2-stable witness `realPartner5` on the `C_5`-based core.
* **NO (`¬ φ.Satisfiable`)**: `triFreeProfile φ hk` admits **no `k`-stable** matching (`K(I) ≥ k + 1`,
  `isKStable_triFree_imp_sat`), while a `(k + 1)`-stable matching always exists by the degree
  threshold theorem (`deg2k_always_k_add_one`, so `K(I) = k + 1 = (Δ + 2)/2` exactly).

Consequently (`deg2k_inapprox_gap`, `deg2k_unsat_exact_ceiling`, `exists_isKStable_deg2kGap_iff`),
distinguishing `K(I) ≤ 2` from `K(I) = k + 1 = (Δ + 2)/2` on triangle-free, 3-colorable graphs of
maximum degree `Δ = 2k` reduces from 3-SAT — giving a zero-`ε` `(Δ + 2)/4` inapproximability gap
matching the trivial algorithm "test `K(I) = 1` via Gusfield & Irving (1989, §4.5); if NO output
`⌈(Δ + 1)/2⌉ = (Δ + 2)/2`". (Without the triangle-free and 3-colorable restrictions, an audit
computed the same `(2` vs `k + 1)` gap on the instance of the public `Complexity/DegreeBoundary.lean`
for `k = 2, …, 6`; this version has no Lean statement for it.)

External facts not formalized in Lean (needed to conclude NP-completeness / NP-hardness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ (triFreeGraph φ k, triFreeProfile φ hk)` is computable in polynomial time
     (by inspection of the explicit constructive preference lists and linear size `card_VTriFree_le`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time);
(iv) under `P ≠ NP` (plus (i)–(ii)), no polynomial-time algorithm approximates `K(I)` within a
     factor strictly below `(k + 1) / 2 = (Δ + 2) / 4` on triangle-free, 3-colorable graphs of
     maximum degree `Δ = 2k`.
-/

namespace Roommates.Complexity.DegreeGap

open Roommates
open Roommates.HighDegSharp
open Roommates.Complexity.DegreeRestrictions
/-! ## Section 5: 2-Stable Completeness (`3-SAT Satisfiable ⇒ 2`-Stable Matching) -/

/-- 1-stable internal matching involution on the bipartite blocker gadget `B_k` (`k ≥ 2`):
`root ↔ x 0`, `yLast ↔ y 0`, `x a ↔ y a` for `a ≥ 1`, `wp a ↔ z a`, `w r ↔ zp r`. -/
private def bipPartner2 {k : ℕ} (hk : 2 ≤ k) : BipGadgetV k → BipGadgetV k
  | .root => .x ⟨0, by omega⟩
  | .yLast => .y ⟨0, by omega⟩
  | .x i => if i.val = 0 then .root else .y i
  | .y i => if i.val = 0 then .yLast else .x i
  | .wp i => .z i
  | .z i => .wp i
  | .w r => .zp r
  | .zp r => .w r

private theorem bipPartner2_invol {k : ℕ} (hk : 2 ≤ k) : Function.Involutive (bipPartner2 hk) := by
  intro u
  cases u with
  | root => simp [bipPartner2]
  | yLast => simp [bipPartner2]
  | x i =>
    dsimp only [bipPartner2]
    by_cases h : i.val = 0
    · rw [if_pos h]; dsimp only [bipPartner2]; congr 1; exact Fin.ext h.symm
    · rw [if_neg h]; dsimp only [bipPartner2]; rw [if_neg h]
  | y i =>
    dsimp only [bipPartner2]
    by_cases h : i.val = 0
    · rw [if_pos h]; dsimp only [bipPartner2]; congr 1; exact Fin.ext h.symm
    · rw [if_neg h]; dsimp only [bipPartner2]; rw [if_neg h]
  | wp _ | z _ | w _ | zp _ => rfl

private theorem bipPartner2_adj {k : ℕ} (hk : 2 ≤ k) (u : BipGadgetV k) :
    bipGadgetAdj u (bipPartner2 hk u) := by
  cases u with
  | root | yLast | wp _ | z _ | w _ | zp _ => simp [bipPartner2, bipGadgetAdj]
  | x i => dsimp only [bipPartner2]; split_ifs <;> simp [bipGadgetAdj]
  | y i => dsimp only [bipPartner2]; split_ifs <;> simp [bipGadgetAdj]

/-- Every edge of `C_5` has at least one endpoint in `{js, fNext5 js, fPrev5 (fPrev5 js)}`. -/
private theorem fin5_c5_edge_good (js j₁ j₂ : Fin 5)
    (h12 : j₂ = fNext5 j₁ ∨ j₂ = fPrev5 j₁) :
    (j₁ = js ∨ j₁ = fNext5 js ∨ j₁ = fPrev5 (fPrev5 js)) ∨
    (j₂ = js ∨ j₂ = fNext5 js ∨ j₂ = fPrev5 (fPrev5 js)) := by
  fin_cases js <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [fNext5, fPrev5]

/-- Strong completeness: every satisfiable 3-SAT formula `φ` yields a **2-stable** matching on
`triFreeProfile φ hk`, for every `k ≥ 2`. -/
theorem sat_imp_exists_is2Stable_deg2kGap (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank 2 μ := by
  rw [← exact21Satisfiable_iff] at hsat
  rcases hsat with ⟨β, hβ⟩
  let jStar : ClauseId φ → Fin 3 := fun c => Classical.choose (hβ c)
  have hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol :=
    fun c => Classical.choose_spec (hβ c)
  let fn : VTriFree φ k → VTriFree φ k := fun
    | .inl v => .inl (realPartner5 β jStar v)
    | .inr ⟨h, i, u⟩ => .inr ⟨h, i, bipPartner2 hk u⟩
  have hfn_invol : Function.Involutive fn := by
    intro v
    rcases v with v | ⟨h, i, u⟩
    · exact congrArg Sum.inl (realPartner5_invol hJ v)
    · exact congrArg (fun x => (Sum.inr ⟨h, (i, x)⟩ : VTriFree φ k)) (bipPartner2_invol hk u)
  let μ : Matching (VTriFree φ k) := ⟨⟨fn, fn, hfn_invol, hfn_invol⟩, hfn_invol⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    intro v
    rcases v with v | ⟨h, i, u⟩
    · rcases realPartner5_adj_or_eq hJ v with hfix | hadj
      · left; exact congrArg Sum.inl hfix
      · right; exact hadj
    · right
      change triFreeAdj φ k (.inr ⟨h, i, u⟩) (.inr ⟨h, i, bipPartner2 hk u⟩)
      simp [triFreeAdj, bipPartner2_adj hk]
  · -- No `2`-blocking pair
    intro u v ⟨hadj, hne, hu, hv⟩
    change triFreeRank φ k u v + 2 ≤ triFreeRank φ k u (μ.val u) at hu
    change triFreeRank φ k v u + 2 ≤ triFreeRank φ k v (μ.val v) at hv
    -- Any vertex whose partner has rank `≤ 2` cannot `2`-improve to any neighbor (rank ≥ 1).
    have hlow2 : ∀ x y : VTriFree φ k, (triFreeGraph φ k).Adj x y →
        triFreeRank φ k x (μ.val x) ≤ 2 →
        ¬ (triFreeRank φ k x y + 2 ≤ triFreeRank φ k x (μ.val x)) := by
      intro x y hxy hle himp
      have hpos := (triFreeRank_bounds_of_adj hk hxy).1
      omega
    -- Gadget vertices with partner rank `1 ≤ 2`: root, yLast, wp, z, w, zp, x 0, y 0.
    have hgad_rank2 : ∀ (h : RealV5 φ) (i : Fin (numPads5 k h)) (g : BipGadgetV k),
        (∀ a : Fin (k - 1), a.val ≠ 0 → g ≠ .x a) →
        (∀ j : Fin (k - 1), j.val ≠ 0 → g ≠ .y j) →
        triFreeRank φ k (.inr ⟨h, i, g⟩) (μ.val (.inr ⟨h, i, g⟩)) ≤ 2 := by
      intro h i g hnex hney
      cases g with
      | root => simp [μ, fn, bipPartner2, triFreeRank]
      | yLast => simp [μ, fn, bipPartner2, triFreeRank]
      | x a =>
        have ha0 : a.val = 0 := by by_contra hne0; exact hnex a hne0 rfl
        simp [μ, fn, bipPartner2, ha0, triFreeRank]
      | y j =>
        have hj0 : j.val = 0 := by by_contra hne0; exact hney j hne0 rfl
        simp [μ, fn, bipPartner2, hj0, triFreeRank]
      | wp a => simp [μ, fn, bipPartner2, triFreeRank]
      | z a => simp [μ, fn, bipPartner2, triFreeRank]
      | w r => simp [μ, fn, bipPartner2, triFreeRank]
      | zp r => simp [μ, fn, bipPartner2, triFreeRank]
    rcases u with a | ⟨h₁, i₁, u₁⟩ <;> rcases v with b | ⟨h₂, i₂, u₂⟩
    · -- Both endpoints are real vertices.
      have hadj_g : (triFreeGraph φ k).Adj (.inl a) (.inl b) := hadj
      change realAdj5 φ a b at hadj
      have hcl_rank_js : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fin3To5 (jStar c))))
            (μ.val (.inl (.cl c (fin3To5 (jStar c))))) ≤ 2 := by
        intro c
        rcases hJ c with ⟨y, pol, hlit, _⟩
        change triFreeRank φ k (.inl (.cl c (fin3To5 (jStar c))))
          (.inl (realPartner5 β jStar (.cl c (fin3To5 (jStar c))))) ≤ 2
        dsimp only [realPartner5]; simp only [↓reduceIte]
        rcases portVertex5_of_clauseLit hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩
        · rw [hp]; simp [triFreeRank, hp]
        · rw [hp]; simp [triFreeRank, hp]
      have hcl_rank_next : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fNext5 (fin3To5 (jStar c)))))
            (μ.val (.inl (.cl c (fNext5 (fin3To5 (jStar c)))))) ≤ 2 := by
        intro c
        set js := fin3To5 (jStar c) with hjs_def
        change triFreeRank φ k (.inl (.cl c (fNext5 js)))
          (.inl (realPartner5 β jStar (.cl c (fNext5 js)))) ≤ 2
        dsimp only [realPartner5]
        simp only [← hjs_def, fNext5_ne js, ↓reduceIte]
        simp only [triFreeRank, RealV5.cl.injEq, true_and, fNext5_ne (fNext5 js), ↓reduceIte]
        omega
      have hcl_rank_pprev : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fPrev5 (fPrev5 (fin3To5 (jStar c))))))
            (μ.val (.inl (.cl c (fPrev5 (fPrev5 (fin3To5 (jStar c))))))) ≤ 2 := by
        intro c
        set js := fin3To5 (jStar c) with hjs_def
        have hd := fin5_c5_distinct js
        change triFreeRank φ k (.inl (.cl c (fPrev5 (fPrev5 js))))
          (.inl (realPartner5 β jStar (.cl c (fPrev5 (fPrev5 js))))) ≤ 2
        dsimp only [realPartner5]
        simp only [← hjs_def, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, ↓reduceIte]
        have hne' : RealV5.cl c (fPrev5 js) ≠ RealV5.cl c (fPrev5 (fPrev5 js)) := by
          intro h; exact (fPrev5_ne (fPrev5 js)).symm (RealV5.cl.inj h).2
        have hnx : RealV5.cl c (fPrev5 js) = RealV5.cl c (fNext5 (fPrev5 (fPrev5 js))) :=
          congrArg (RealV5.cl c) (fNext5_fPrev5 (fPrev5 js)).symm
        dsimp only [triFreeRank]; rw [if_neg hne', if_pos hnx]; omega
      have hvarA_true_low : ∀ y : Occ φ, β y = true →
          triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) ≤ 2 := by
        intro y hby
        change triFreeRank φ k (.inl (.varA y)) (.inl (realPartner5 β jStar (.varA y))) ≤ 2
        simp [realPartner5, hby, triFreeRank]
      have hvarB_false_low : ∀ (y : Occ φ) (t : Fin 2), β y = false →
          triFreeRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t))) ≤ 2 := by
        intro y t hby
        change triFreeRank φ k (.inl (.varB y t)) (.inl (realPartner5 β jStar (.varB y t))) ≤ 2
        simp [realPartner5, hby, triFreeRank]
      have hvarB0_true_low : ∀ y : Occ φ, β y = true →
          triFreeRank φ k (.inl (.varB y ⟨0, by decide⟩))
            (μ.val (.inl (.varB y ⟨0, by decide⟩))) ≤ 2 := by
        intro y hby
        change triFreeRank φ k (.inl (.varB y ⟨0, by decide⟩))
          (.inl (realPartner5 β jStar (.varB y ⟨0, by decide⟩))) ≤ 2
        simp [realPartner5, hby, triFreeRank]
      have hvarA_not_imp_cl : ∀ (y : Occ φ) (c : ClauseId φ) (j : Fin 5),
          realAdj5 φ (.varA y) (.cl c j) →
          ¬ (triFreeRank φ k (.inl (.varA y)) (.inl (.cl c j)) + 2 ≤
            triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y)))) := by
        intro y c j hrel himp
        rcases hrel with ⟨rfl, rfl⟩
        have hle : triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) ≤ k + 3 := by
          change triFreeRank φ k (.inl (.varA y)) (.inl (realPartner5 β jStar (.varA y))) ≤ k + 3
          dsimp only [realPartner5]; split_ifs <;> simp [triFreeRank]
        have hlhs : triFreeRank φ k (.inl (.varA y)) (.inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2))) = k + 2 := by
          simp [triFreeRank]
        rw [hlhs] at himp; omega
      have hvarP_not_imp_cl : ∀ (y : Occ φ) (t : Fin 2) (c : ClauseId φ) (j : Fin 5),
          realAdj5 φ (.varP y t) (.cl c j) →
          ¬ (triFreeRank φ k (.inl (.varP y t)) (.inl (.cl c j)) + 2 ≤
            triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t)))) := by
        intro y t c j hrel himp
        rcases hrel with ⟨rfl, rfl⟩
        have hle : triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) ≤ 3 := by
          change triFreeRank φ k (.inl (.varP y t)) (.inl (realPartner5 β jStar (.varP y t))) ≤ 3
          dsimp only [realPartner5]; split_ifs <;> simp [triFreeRank]
        have hlhs : triFreeRank φ k (.inl (.varP y t)) (.inl (.cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2))) = 2 := by
          simp [triFreeRank]
        rw [hlhs] at himp; omega
      have hvarP_imp_varB : ∀ (y : Occ φ) (t : Fin 2),
          triFreeRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + 2 ≤
            triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) →
          β y = true ∧ t = ⟨0, by decide⟩ := by
        intro y t himp
        change triFreeRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + 2 ≤
          triFreeRank φ k (.inl (.varP y t)) (.inl (realPartner5 β jStar (.varP y t))) at himp
        cases hby : β y
        · simp [realPartner5, hby, triFreeRank] at himp
        · refine ⟨rfl, ?_⟩
          fin_cases t
          · rfl
          · exfalso
            dsimp only [realPartner5] at himp
            simp only [hby, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
            split_ifs at himp <;> simp [triFreeRank] at himp
      cases a with
      | cl c₁ j₁ =>
        cases b with
        | cl c₂ j₂ =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, h12⟩
          rcases fin5_c5_edge_good (fin3To5 (jStar c₁)) j₁ j₂ h12 with
            (rfl | rfl | rfl) | (rfl | rfl | rfl)
          · exact hlow2 _ _ hadj_g (hcl_rank_js c₁) hu
          · exact hlow2 _ _ hadj_g (hcl_rank_next c₁) hu
          · exact hlow2 _ _ hadj_g (hcl_rank_pprev c₁) hu
          · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hcl_rank_js c₁) hv
          · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hcl_rank_next c₁) hv
          · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hcl_rank_pprev c₁) hv
        | varA y => exact hvarA_not_imp_cl y c₁ j₁ (realAdj5_symm hadj) hv
        | varB y t => exact absurd hadj (portVertex5_ne_varB φ c₁ j₁ y t)
        | varP y t => exact hvarP_not_imp_cl y t c₁ j₁ (realAdj5_symm hadj) hv
      | varA y =>
        cases b with
        | cl c₂ j₂ => exact hvarA_not_imp_cl y c₂ j₂ hadj hu
        | varA _ => simp only [realAdj5] at hadj
        | varB y' t =>
          simp only [realAdj5] at hadj; subst hadj
          cases hby : β y
          · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hvarB_false_low y t hby) hv
          · exact hlow2 _ _ hadj_g (hvarA_true_low y hby) hu
        | varP _ _ => simp only [realAdj5] at hadj
      | varB y t =>
        cases b with
        | cl _ _ => simp only [realAdj5] at hadj
        | varA y' =>
          simp only [realAdj5] at hadj; subst hadj
          cases hby : β y
          · exact hlow2 _ _ hadj_g (hvarB_false_low y t hby) hu
          · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hvarA_true_low y hby) hv
        | varB _ _ => simp only [realAdj5] at hadj
        | varP y' t' =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
          rcases hvarP_imp_varB y t hv with ⟨hby, rfl⟩
          exact hlow2 _ _ hadj_g (hvarB0_true_low y hby) hu
      | varP y t =>
        cases b with
        | cl c₂ j₂ => exact hvarP_not_imp_cl y t c₂ j₂ hadj hu
        | varA _ => simp only [realAdj5] at hadj
        | varB y' t' =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
          rcases hvarP_imp_varB y t hu with ⟨hby, rfl⟩
          exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g) (hvarB0_true_low y hby) hv
        | varP _ _ => simp only [realAdj5] at hadj
    · -- Real vertex `a` vs gadget root
      have hadj_g : (triFreeGraph φ k).Adj (.inl a) (.inr ⟨h₂, i₂, u₂⟩) := hadj
      cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
      subst hadj
      exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g)
        (hgad_rank2 a i₂ .root (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hv
    · -- Gadget root vs real vertex `b`
      have hadj_g : (triFreeGraph φ k).Adj (.inr ⟨h₁, i₁, u₁⟩) (.inl b) := hadj
      cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at hadj
      subst hadj
      exact hlow2 _ _ hadj_g
        (hgad_rank2 b i₁ .root (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hu
    · -- Both endpoints inside the same `B_k` gadget (`bipPartner2` is even 1-stable!).
      have hadj_g : (triFreeGraph φ k).Adj (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₂, i₂, u₂⟩) := hadj
      simp only [triFreeGraph, triFreeAdj] at hadj
      rcases hadj with ⟨rfl, rfl, hgad⟩
      cases u₁ with
      | x a =>
        by_cases ha0 : a.val = 0
        · exact hlow2 _ _ hadj_g
            (hgad_rank2 h₁ i₁ (.x a) (fun a' hne0 heq => hne0 (by cases heq; exact ha0))
              (fun _ _ h => by cases h)) hu
        · cases u₂ with
          | y j =>
            by_cases hj0 : j.val = 0
            · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g)
                (hgad_rank2 h₁ i₁ (.y j) (fun _ _ h => by cases h)
                  (fun j' hne0 heq => hne0 (by cases heq; exact hj0))) hv
            · -- Both `a ≠ 0` and `j ≠ 0`: `x a ↔ y a` and `y j ↔ x j`
              have hru : triFreeRank φ k (.inr ⟨h₁, i₁, .x a⟩) (.inr ⟨h₁, i₁, .y j⟩) = j.val + 2 := by
                simp [triFreeRank]
              have hrpu : triFreeRank φ k (.inr ⟨h₁, i₁, .x a⟩) (μ.val (.inr ⟨h₁, i₁, .x a⟩)) = a.val + 2 := by
                simp [μ, fn, bipPartner2, ha0, triFreeRank]
              have hrv : triFreeRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .x a⟩) = k + 1 + a.val := by
                simp [triFreeRank]
              have hrpv : triFreeRank φ k (.inr ⟨h₁, i₁, .y j⟩) (μ.val (.inr ⟨h₁, i₁, .y j⟩)) = k + 1 + j.val := by
                simp [μ, fn, bipPartner2, hj0, triFreeRank]
              rw [hru, hrpu] at hu
              rw [hrv, hrpv] at hv
              omega
          | x _ => simp [bipGadgetAdj] at hgad
          | _ =>
            exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g)
              (hgad_rank2 h₁ i₁ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hv
      | y j =>
        by_cases hj0 : j.val = 0
        · exact hlow2 _ _ hadj_g
            (hgad_rank2 h₁ i₁ (.y j) (fun _ _ h => by cases h)
              (fun j' hne0 heq => hne0 (by cases heq; exact hj0))) hu
        · cases u₂ with
          | x a =>
            by_cases ha0 : a.val = 0
            · exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g)
                (hgad_rank2 h₁ i₁ (.x a) (fun a' hne0 heq => hne0 (by cases heq; exact ha0))
                  (fun _ _ h => by cases h)) hv
            · have hru : triFreeRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .x a⟩) = k + 1 + a.val := by
                simp [triFreeRank]
              have hrpu : triFreeRank φ k (.inr ⟨h₁, i₁, .y j⟩) (μ.val (.inr ⟨h₁, i₁, .y j⟩)) = k + 1 + j.val := by
                simp [μ, fn, bipPartner2, hj0, triFreeRank]
              have hrv : triFreeRank φ k (.inr ⟨h₁, i₁, .x a⟩) (.inr ⟨h₁, i₁, .y j⟩) = j.val + 2 := by
                simp [triFreeRank]
              have hrpv : triFreeRank φ k (.inr ⟨h₁, i₁, .x a⟩) (μ.val (.inr ⟨h₁, i₁, .x a⟩)) = a.val + 2 := by
                simp [μ, fn, bipPartner2, ha0, triFreeRank]
              rw [hru, hrpu] at hu
              rw [hrv, hrpv] at hv
              omega
          | y _ => simp [bipGadgetAdj] at hgad
          | _ =>
            exact hlow2 _ _ ((triFreeGraph φ k).symm hadj_g)
              (hgad_rank2 h₁ i₁ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hv
      | _ =>
        exact hlow2 _ _ hadj_g
          (hgad_rank2 h₁ i₁ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)) hu

/-! ## Section 6: Main Theorems — Zero-Loss `(Δ + 2)/4` Gap at `Δ = 2k` -/

/-- **Extremal upper bound at `k + 1`**: because `deg(v) ≤ 2k ≤ 2(k + 1) - 1`, every instance
`triFreeProfile φ hk` ALWAYS admits a `(k + 1)`-stable matching (`Roommates.degreeThreshold_eq`). -/
theorem deg2k_always_k_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank (k + 1) μ := by
  have hspec := Roommates.degreeThreshold_spec (2 * (k + 1) - 1)
  have heq : Roommates.degreeThreshold (2 * (k + 1) - 1) = k + 1 := by
    rw [Roommates.degreeThreshold_eq]; omega
  rw [heq] at hspec
  exact hspec.2 (VTriFree φ k) (triFreeGraph φ k) (triFreeProfile φ hk)
    (fun v => le_trans (triFreeGraph_degree_le φ hk v) (by omega))

/-- **Zero-loss `(2 vs k)` gap at maximum degree `Δ ≤ 2k`** (simultaneously triangle-free and
3-colorable):
* `φ` satisfiable ⇒ `2`-stable matching exists (`K(I) ≤ 2`);
* `k`-stable matching exists ⇒ `φ` satisfiable (so UNSAT ⇒ `K(I) ≥ k + 1`). -/
theorem deg2k_inapprox_gap (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (φ.Satisfiable →
      ∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank 2 μ) ∧
    ((∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) →
      φ.Satisfiable) :=
  ⟨sat_imp_exists_is2Stable_deg2kGap φ hk, isKStable_triFree_imp_sat φ hk⟩

/-- **Exact extremal ceiling on UNSAT**: when `φ` is unsatisfiable, `triFreeProfile φ hk` has no
`k`-stable matching and admits a `(k + 1)`-stable matching, pinning `K(I) = k + 1 = (Δ + 2)/2`
with zero loss. -/
theorem deg2k_unsat_exact_ceiling (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    (¬ ∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) ∧
    (∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank (k + 1) μ) :=
  ⟨fun h => hunsat (isKStable_triFree_imp_sat φ hk h), deg2k_always_k_add_one φ hk⟩

/-- **Simultaneous equivalence across the whole gap `2 ≤ r ≤ k`**: for every `r` in `[2, k]`,
`triFreeProfile φ hk` admits an `r`-stable matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_deg2kGap_iff (φ : Formula) {k r : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hrk : r ≤ k) :
    (∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank r μ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact isKStable_triFree_imp_sat φ hk ⟨μ, hμ.mono hrk⟩
  · intro hsat
    rcases sat_imp_exists_is2Stable_deg2kGap φ hk hsat with ⟨μ, hμ⟩
    exact ⟨μ, hμ.mono hr2⟩

end Roommates.Complexity.DegreeGap
