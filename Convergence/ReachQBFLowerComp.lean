import Convergence.ReachQBFLowerDefs

/-!
Completeness of the degree-`(2k + 1)` QBF reduction.
Proves `Φ.eval = true → ∃ μ', HTReachable (lowerHT Φ) (lowerStart Φ) μ' ∧ HTStable (lowerHT Φ) μ'`.
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-! ### Section 1: Generic `HTStep` helpers and `CallV` 4-phase transition lemmas -/

theorem ht_accept_step {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ μ' : Matching C} (hstep : HTStep G μ μ') : HTAccept G μ' := by
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hb.1)
  intro x
  change blockingMoveFun μ u v x = x ∨ blockingMoveFun μ u v x ∈ (G.node x).neighbors
  unfold blockingMoveFun
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte]; right; exact hb.1
  · by_cases hxv : x = v
    · subst hxv; simp only [huv.symm, ↓reduceIte]; right; exact G.symm u x hb.1
    · by_cases hxpu : x = μ.val u
      · subst hxpu; simp only [hxu, hxv, ↓reduceIte]; left; rfl
      · by_cases hxpv : x = μ.val v
        · subst hxpv; simp only [hxu, hxv, hxpu, ↓reduceIte]; left; rfl
        · simp only [hxu, hxv, hxpu, hxpv, ↓reduceIte]; exact hacc x

theorem ht_accept_reachable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ μ' : Matching C} (hacc : HTAccept G μ)
    (hr : HTReachable G μ μ') : HTAccept G μ' := by
  induction hr with
  | refl => exact hacc
  | tail _ hstep _ => exact ht_accept_step G hstep

/-- Build a single `HTStep` where unmatched `u` is accepted by `v` via `v`'s strong incoming slot `si`. -/
theorem ht_step_si {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ : Matching C} (hacc : HTAccept G μ)
    {u v : C} (hu : μ.val u = u) (hsi : (G.node v).si = some u)
    (hout : μ.val v ∈ (G.node v).outs) :
    ∃ μ', HTStep G μ μ' ∧
      μ'.val u = v ∧ μ'.val v = u ∧ μ'.val (μ.val v) = μ.val v ∧
      (∀ x, x ≠ u → x ≠ v → x ≠ μ.val v → μ'.val x = μ.val x) := by
  have hunbr : u ∈ (G.node v).neighbors := by
    rw [HTNode.mem_neighbors_iff]; exact Or.inl (Or.inl hsi)
  have hvnbr : v ∈ (G.node u).neighbors := G.symm v u hunbr
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hvnbr)
  have hne : μ.val u ≠ v := by rw [hu]; exact huv
  have hb : HTBlocking G μ u v :=
    ⟨hvnbr, hne, ⟨hvnbr, Or.inl hu⟩, ⟨hunbr, Or.inr (Or.inl ⟨hsi, hout⟩)⟩⟩
  have hpu : μ.val v ≠ u := by
    intro h; have := congrArg μ.val h; rw [μ.property, hu] at this; exact huv this.symm
  have hpv : μ.val v ≠ v := by
    intro h; rw [h] at hout
    exact G.irrefl v ((HTNode.mem_neighbors_iff _ _).mpr (Or.inr ((HTNode.mem_outs_iff _ _).mp hout)))
  refine ⟨blockingMove μ huv hne, ⟨hacc, u, v, hb, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change blockingMoveFun μ u v u = v; simp [blockingMoveFun]
  · change blockingMoveFun μ u v v = u; simp [blockingMoveFun, huv.symm]
  · change blockingMoveFun μ u v (μ.val v) = μ.val v
    simp [blockingMoveFun, hpu, hpv]
  · intro x hxu hxv hxpv
    change blockingMoveFun μ u v x = μ.val x
    simp [blockingMoveFun, hxu, hxv, hu, hxpv]

/-- Build a single `HTStep` where unmatched `u` is accepted by `v` via `v`'s weak incoming slot `wi`. -/
theorem ht_step_wi {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ : Matching C} (hacc : HTAccept G μ)
    {u v : C} (hu : μ.val u = u) (hwi : (G.node v).wi = some u)
    (hhi : (G.node v).hi = some (μ.val v)) :
    ∃ μ', HTStep G μ μ' ∧
      μ'.val u = v ∧ μ'.val v = u ∧ μ'.val (μ.val v) = μ.val v ∧
      (∀ x, x ≠ u → x ≠ v → x ≠ μ.val v → μ'.val x = μ.val x) := by
  have hunbr : u ∈ (G.node v).neighbors := by
    rw [HTNode.mem_neighbors_iff]; exact Or.inl (Or.inr hwi)
  have hvnbr : v ∈ (G.node u).neighbors := G.symm v u hunbr
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hvnbr)
  have hne : μ.val u ≠ v := by rw [hu]; exact huv
  have hb : HTBlocking G μ u v :=
    ⟨hvnbr, hne, ⟨hvnbr, Or.inl hu⟩, ⟨hunbr, Or.inr (Or.inr ⟨hwi, hhi⟩)⟩⟩
  have hpu : μ.val v ≠ u := by
    intro h; have := congrArg μ.val h; rw [μ.property, hu] at this; exact huv this.symm
  have hpv : μ.val v ≠ v := by
    intro h; rw [h] at hhi
    exact G.irrefl v ((HTNode.mem_neighbors_iff _ _).mpr (Or.inr (Or.inr hhi)))
  refine ⟨blockingMove μ huv hne, ⟨hacc, u, v, hb, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change blockingMoveFun μ u v u = v; simp [blockingMoveFun]
  · change blockingMoveFun μ u v v = u; simp [blockingMoveFun, huv.symm]
  · change blockingMoveFun μ u v (μ.val v) = μ.val v
    simp [blockingMoveFun, hpu, hpv]
  · intro x hxu hxv hxpv
    change blockingMoveFun μ u v x = μ.val x
    simp [blockingMoveFun, hxu, hxv, hu, hxpv]

/-- Any acceptable matching in `lowerHT Φ` with unique single `.inl .fin0` is `HTStable`. -/
theorem ht_stable_of_fin0 (Φ : QBF) {μ : Matching (LowerCoreV Φ)}
    (hacc : HTAccept (lowerHT Φ) μ) (huniq : ∀ x, μ.val x = x ↔ x = .inl .fin0) :
    HTStable (lowerHT Φ) μ := by
  refine ⟨hacc, fun u v hb => ?_⟩
  have hfin0 : μ.val (.inl .fin0) = .inl .fin0 := (huniq _).mpr rfl
  have hfin_ne : μ.val (.inl .fin) ≠ .inl .fin := by
    intro h; have := (huniq _).mp h; cases this
  have hfin_out : μ.val (.inl .fin) = .inr (.inl (LowerModV.out (lowerCompileProg Φ))) := by
    rcases hacc (.inl .fin) with h | h
    · exact absurd h hfin_ne
    · rw [HTNode.mem_neighbors_iff] at h
      simp only [lowerHT, htGraphOfOriented, lowerHTNode, HTNode.isIn, HTNode.isOut,
        Option.some.injEq, reduceCtorEq, or_false] at h
      rcases h with h | h
      · exact h.symm
      · exfalso
        have := congrArg μ.val h.symm
        rw [μ.property, hfin0] at this
        cases this
  have hsing := ht_no_double_divorce (lowerHT Φ) hb
  have hcontra : ∀ (w : LowerCoreV Φ),
      HTBlocking (lowerHT Φ) μ (.inl .fin0) w → False := by
    intro w hbw
    have hw : w = .inl .fin := by
      have hm := hbw.1
      rw [HTNode.mem_neighbors_iff] at hm
      simp only [lowerHT, htGraphOfOriented, lowerHTNode, HTNode.isIn, HTNode.isOut,
        Option.some.injEq, reduceCtorEq, or_false] at hm
      exact hm.symm
    subst hw
    rcases hbw.2.2.2.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact hfin_ne h1
    · rw [hfin_out] at h2
      simp [lowerHT, htGraphOfOriented, lowerHTNode, HTNode.outs, optToList] at h2
    · simp [lowerHT, htGraphOfOriented, lowerHTNode] at h3
  rcases hsing with hu | hv
  · have hEq := (huniq u).mp hu; subst hEq; exact hcontra v hb
  · have hEq := (huniq v).mp hv; subst hEq
    exact hcontra u ⟨(lowerHT Φ).symm u (.inl .fin0) hb.1,
      fun h => hb.2.1 (by rw [← h, μ.property]), hb.2.2.2, hb.2.2.1⟩

/-! #### Local trace engine for `CallV` (`T1`, `T2`, `T3`, `T4`) -/

/-- Extended `CallV` domain with 4 external boundary slots: `0=caller, 1=mEnt, 2=mOut, 3=ret`. -/
abbrev CallExt := CallV ⊕ Fin 4

def callExtNode (v : CallV) : HTNode CallExt :=
  callHTNode Sum.inl (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) v

def callExtActive (mask : Fin 4 → Bool) : CallExt → Bool
  | .inl _ => true
  | .inr i => mask i

/-- Functorial map on `HTNode` slots. -/
def HTNode.map {α β : Type} (f : α → β) (n : HTNode α) : HTNode β where
  si := n.si.map f
  wi := n.wi.map f
  lo := n.lo.map f
  hi := n.hi.map f

/-- Map a `CallExt` vertex into a host `HTGraph C` via `emb` and 4 port vertices. -/
def callExtEmb {C : Type} (emb : CallV → C) (ports : Fin 4 → C) : CallExt → C
  | .inl v => emb v
  | .inr i => ports i

/-- `callHTNode` is the image of `callExtNode` under `callExtEmb`. -/
theorem callHTNode_eq_map {C : Type} (emb : CallV → C) (ports : Fin 4 → C) (v : CallV) :
    callHTNode emb (ports 0) (ports 1) (ports 2) (ports 3) v =
      (callExtNode v).map (callExtEmb emb ports) := by
  cases v with
  | logic u => cases u <;> rfl
  | so s => cases s <;> rfl
  | sg s => cases s <;> rfl
  | sr s => cases s <;> rfl

/-- One local step on `CallExt` with explicit former partner `w` (linear kernel reduction). -/
def callExtStepFun (f : CallExt → CallExt) (u : CallExt) (v : CallV) (w : CallExt) :
    CallExt → CallExt :=
  fun x =>
    if x = u then .inl v
    else if x = .inl v then u
    else if x = w then w
    else f x

/-- Decidable check that `(u, v, w)` is a valid `CallExt` step from `f` under `mask`. -/
def callExtStepOk (mask : Fin 4 → Bool) (f : CallExt → CallExt)
    (u : CallExt) (v : CallV) (w : CallExt) : Bool :=
  callExtActive mask u &&
  callExtActive mask w &&
  decide (f u = u) && decide (f (.inl v) = w) &&
  decide (w ≠ .inl v) && decide (u ≠ .inl v) &&
  ((decide ((callExtNode v).si = some u) &&
      (decide ((callExtNode v).lo = some w) || decide ((callExtNode v).hi = some w))) ||
   (decide ((callExtNode v).wi = some u) && decide ((callExtNode v).hi = some w)))

/-- Boolean validity check for a trace on `CallExt`. -/
def callExtTraceOk (mask : Fin 4 → Bool) :
    (CallExt → CallExt) → List (CallExt × CallV × CallExt) → Bool
  | _, [] => true
  | f, (u, v, w) :: rest =>
      callExtStepOk mask f u v w && callExtTraceOk mask (callExtStepFun f u v w) rest

/-- Resulting matching function after executing a trace on `CallExt`. -/
def callExtTraceFun : (CallExt → CallExt) → List (CallExt × CallV × CallExt) → CallExt → CallExt
  | f, [] => f
  | f, (u, v, w) :: rest => callExtTraceFun (callExtStepFun f u v w) rest

/-- Lift any verified `CallExt` trace to an `HTReachable` path in any `HTGraph C`
containing a `CallV` subgadget whose active ports are distinct from all `CallV` vertices
and from each other. -/
theorem lift_callExtTrace {C : Type} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (emb : CallV → C) (ports : Fin 4 → C) (mask : Fin 4 → Bool)
    (hinj : ∀ x y : CallExt, callExtActive mask x = true → callExtActive mask y = true →
      callExtEmb emb ports x = callExtEmb emb ports y → x = y)
    (hnode : ∀ v : CallV,
      G.node (emb v) = (callExtNode v).map (callExtEmb emb ports))
    (tr : List (CallExt × CallV × CallExt))
    (f g : CallExt → CallExt)
    (hok : callExtTraceOk mask f tr = true)
    (hres : callExtTraceFun f tr = g)
    (μ : Matching C) (hacc : HTAccept G μ)
    (hmatch : ∀ x : CallExt, callExtActive mask x = true →
      μ.val (callExtEmb emb ports x) = callExtEmb emb ports (f x)) :
    ∃ μ', HTReachable G μ μ' ∧ HTAccept G μ' ∧
      (∀ x : CallExt, callExtActive mask x = true →
        μ'.val (callExtEmb emb ports x) = callExtEmb emb ports (g x)) ∧
      (∀ z : C, (∀ x : CallExt, callExtActive mask x = true → callExtEmb emb ports x ≠ z) →
        μ'.val z = μ.val z) := by
  induction tr generalizing f μ with
  | nil =>
      subst hres
      exact ⟨μ, .refl, hacc, hmatch, fun _ _ => rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨u, v, w⟩
      simp only [callExtTraceOk, Bool.and_eq_true] at hok
      rcases hok with ⟨hstep, hrest⟩
      simp only [callExtTraceFun] at hres
      simp only [callExtStepOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstep
      rcases hstep with ⟨⟨⟨⟨⟨⟨huAct, hwAct⟩, hfu⟩, hfw⟩, _hwne⟩, _hune⟩, hpref⟩
      have hμu : μ.val (callExtEmb emb ports u) = callExtEmb emb ports u := by
        rw [hmatch u huAct, hfu]
      have hμv : μ.val (emb v) = callExtEmb emb ports w := by
        have := hmatch (.inl v) rfl
        simpa [callExtEmb, hfw] using this
      have hstepEx : ∃ μ1, HTStep G μ μ1 ∧
          μ1.val (callExtEmb emb ports u) = emb v ∧
          μ1.val (emb v) = callExtEmb emb ports u ∧
          μ1.val (μ.val (emb v)) = μ.val (emb v) ∧
          (∀ z, z ≠ callExtEmb emb ports u → z ≠ emb v → z ≠ μ.val (emb v) → μ1.val z = μ.val z) := by
        rcases hpref with ⟨hsi, hout⟩ | ⟨hwi, hhi⟩
        · apply ht_step_si G hacc hμu
          · rw [hnode v]; simp [HTNode.map, hsi]
          · rw [hnode v, HTNode.mem_outs_iff, hμv]
            rcases hout with hlo | hhi
            · left; simp [HTNode.map, hlo]
            · right; simp [HTNode.map, hhi]
        · apply ht_step_wi G hacc hμu
          · rw [hnode v]; simp [HTNode.map, hwi]
          · rw [hnode v, hμv]; simp [HTNode.map, hhi]
      rcases hstepEx with ⟨μ1, hstepG, h1u, h1v, h1w, h1other⟩
      have hacc1 : HTAccept G μ1 := ht_accept_step G hstepG
      have hmatch1 : ∀ x : CallExt, callExtActive mask x = true →
          μ1.val (callExtEmb emb ports x) = callExtEmb emb ports (callExtStepFun f u v w x) := by
        intro x hxAct
        simp only [callExtStepFun]
        by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte]; exact h1u
        · have hne1 : callExtEmb emb ports x ≠ callExtEmb emb ports u := fun heq =>
            hxu (hinj x u hxAct huAct heq)
          simp only [hxu, ↓reduceIte]
          by_cases hxv : x = .inl v
          · subst hxv; simp only [↓reduceIte]; exact h1v
          · have hne2 : callExtEmb emb ports x ≠ emb v := fun heq =>
              hxv (hinj x (.inl v) hxAct rfl heq)
            simp only [hxv, ↓reduceIte]
            by_cases hxw : x = w
            · subst hxw; simp only [↓reduceIte]; rw [← hμv]; exact h1w
            · have hne3 : callExtEmb emb ports x ≠ μ.val (emb v) := by
                rw [hμv]; exact fun heq => hxw (hinj x w hxAct hwAct heq)
              simp only [hxw, ↓reduceIte]
              rw [h1other _ hne1 hne2 hne3, hmatch x hxAct]
      rcases ih (callExtStepFun f u v w) hrest hres μ1 hacc1 hmatch1 with
        ⟨μ', hreach, hacc', hmatch', hout'⟩
      refine ⟨μ', .head hstepG hreach, hacc', hmatch', ?_⟩
      intro z hz
      rw [hout' z hz]
      have hzu : z ≠ callExtEmb emb ports u := (hz u huAct).symm
      have hzv : z ≠ emb v := (hz (.inl v) rfl).symm
      have hzw : z ≠ μ.val (emb v) := by rw [hμv]; exact (hz w hwAct).symm
      exact h1other z hzu hzv hzw

/-- Helper: prove `f x = g x` for all `x : CallExt` by finite case split (`rfl`). -/
theorem callExt_funext {f g : CallExt → CallExt}
    (h1 : ∀ u : CallLogicV, f (.inl (.logic u)) = g (.inl (.logic u)))
    (h2 : ∀ s : SinkV, f (.inl (.so s)) = g (.inl (.so s)))
    (h3 : ∀ s : SinkV, f (.inl (.sg s)) = g (.inl (.sg s)))
    (h4 : ∀ s : SinkV, f (.inl (.sr s)) = g (.inl (.sr s)))
    (h5 : ∀ i : Fin 4, f (.inr i) = g (.inr i)) :
    f = g := by
  funext x
  rcases x with (u | s | s | s) | i
  · exact h1 u
  · exact h2 s
  · exact h3 s
  · exact h4 s
  · exact h5 i

private abbrev cL (u : CallLogicV) : CallExt := .inl (.logic u)

/-- Quiescent `CallExt` matching (`callPartner` on `CallV`, all 4 ports unmatched). -/
def callInitExt : CallExt → CallExt
  | .inl u => .inl (callPartner u)
  | .inr i => .inr i

/-- State after `T1` (4 steps): `caller ↔ A`, `E` single. -/
def callMid1Ext : CallExt → CallExt
  | .inr 0 => cL .A
  | .inl (.logic .A) => .inr 0
  | .inl (.logic .x0) => cL .g
  | .inl (.logic .g) => cL .x0
  | .inl (.logic .g_hi) => cL .e0
  | .inl (.logic .e0) => cL .g_hi
  | .inl (.logic .e1) => cL .e2
  | .inl (.logic .e2) => cL .e1
  | .inl (.logic .E) => cL .E
  | x => callInitExt x

/-- State entering `T2`: `callMid1Ext` with `E ↔ mEnt` (`mOut` single). -/
def callMid1EnteredExt : CallExt → CallExt
  | .inl (.logic .E) => .inr 1
  | .inr 1 => cL .E
  | x => callMid1Ext x

/-- State after `T2` (8 steps): `mOut ↔ O`, `mEnt` single, `E ↔ e2`. -/
def callMid2Ext : CallExt → CallExt
  | .inr 0 => cL .A
  | .inl (.logic .A) => .inr 0
  | .inr 2 => cL .O
  | .inl (.logic .O) => .inr 2
  | .inl (.logic .o0) => cL .x0
  | .inl (.logic .x0) => cL .o0
  | .inl (.logic .g) => cL .b_hi
  | .inl (.logic .b_hi) => cL .g
  | .inl (.logic .g_hi) => cL .e0
  | .inl (.logic .e0) => cL .g_hi
  | .inl (.logic .b) => cL .b_r
  | .inl (.logic .b_r) => cL .b
  | .inl (.logic .b_r1) => cL .b_m0
  | .inl (.logic .b_m0) => cL .b_r1
  | .inl (.logic .b_m1) => cL .s0
  | .inl (.logic .s0) => cL .b_m1
  | .inl (.logic .s1) => cL .e1
  | .inl (.logic .e1) => cL .s1
  | x => callInitExt x

/-- State entering `T3`: `callMid2Ext` with `O` single (`mOut` pulled back by body T4). -/
def callMid2RetExt : CallExt → CallExt
  | .inr 2 => .inr 2
  | .inl (.logic .O) => cL .O
  | x => callMid2Ext x

/-- Clean done state after `T3` (7 steps): `caller ↔ A`, `B` single. -/
def callDoneExt : CallExt → CallExt
  | .inr 0 => cL .A
  | .inl (.logic .A) => .inr 0
  | .inl (.logic .x0) => cL .b
  | .inl (.logic .b) => cL .x0
  | .inl (.logic .g) => cL .b_hi
  | .inl (.logic .b_hi) => cL .g
  | .inl (.logic .g_hi) => cL .e0
  | .inl (.logic .e0) => cL .g_hi
  | .inl (.logic .b_r) => cL .b_r2
  | .inl (.logic .b_r2) => cL .b_r
  | .inl (.logic .b_r1) => cL .b_r3
  | .inl (.logic .b_r3) => cL .b_r1
  | .inl (.logic .e1) => cL .s1
  | .inl (.logic .s1) => cL .e1
  | .inl (.logic .s0) => cL .u0
  | .inl (.logic .u0) => cL .s0
  | .inl (.logic .u1) => cL .s2
  | .inl (.logic .s2) => cL .u1
  | .inl (.logic .B) => cL .B
  | x => callInitExt x

/-- State entering `T4`: `callDoneExt` with `A` single and `B ↔ ret`. -/
def callDoneT4Ext : CallExt → CallExt
  | .inr 0 => .inr 0
  | .inl (.logic .A) => cL .A
  | .inl (.logic .B) => .inr 3
  | .inr 3 => cL .B
  | x => callDoneExt x

def traceCallT1 : List (CallExt × CallV × CallExt) :=
  [(.inr 0, .logic .A, cL .x0),
   (cL .x0, .logic .g, cL .g_hi),
   (cL .g_hi, .logic .e0, cL .e1),
   (cL .e1, .logic .e2, cL .E)]

def traceCallT2 : List (CallExt × CallV × CallExt) :=
  [(.inr 2, .logic .O, cL .o0),
   (cL .o0, .logic .x0, cL .g),
   (cL .g, .logic .b_hi, cL .b),
   (cL .b, .logic .b_r, cL .b_r1),
   (cL .b_r1, .logic .b_m0, cL .b_m1),
   (cL .b_m1, .logic .s0, cL .s1),
   (cL .s1, .logic .e1, cL .e2),
   (cL .e2, .logic .E, .inr 1)]

def traceCallT3 : List (CallExt × CallV × CallExt) :=
  [(cL .O, .logic .o0, cL .x0),
   (cL .x0, .logic .b, cL .b_r),
   (cL .b_r, .logic .b_r2, cL .b_r3),
   (cL .b_r3, .logic .b_r1, cL .b_m0),
   (cL .b_m0, .logic .b_m1, cL .s0),
   (cL .s0, .logic .u0, cL .u1),
   (cL .u1, .logic .s2, cL .B)]

def traceCallT4 : List (CallExt × CallV × CallExt) :=
  [(cL .A, .logic .x0, cL .b),
   (cL .b, .logic .t0, cL .t1),
   (cL .t1, .logic .g, cL .b_hi),
   (cL .b_hi, .logic .b, cL .t0),
   (cL .t0, .logic .t1, cL .g),
   (cL .g, .logic .g_hi, cL .e0),
   (cL .e0, .logic .r0, cL .r1),
   (cL .r1, .logic .q0, cL .q1),
   (cL .q1, .logic .b_r3, cL .b_r1),
   (cL .b_r1, .logic .q1, cL .b_r3),
   (cL .b_r3, .logic .b_r, cL .b_r2),
   (cL .b_r2, .logic .b_r3, cL .b_r),
   (cL .b_r, .logic .b_r1, cL .q1),
   (cL .q1, .logic .b_m0, cL .b_m1),
   (cL .b_m1, .logic .s0, cL .u0),
   (cL .u0, .logic .e0, cL .r0),
   (cL .r0, .logic .r1, cL .q0),
   (cL .q0, .logic .q1, cL .b_m0),
   (cL .b_m0, .logic .b_m1, cL .s0),
   (cL .s0, .logic .s1, cL .e1),
   (cL .e1, .logic .u0, cL .e0),
   (cL .e0, .logic .e1, cL .u0),
   (cL .u0, .logic .u1, cL .s2),
   (cL .s2, .logic .B, .inr 3)]

theorem callExtTraceOk_T1 :
    callExtTraceOk (fun i => i == 0) callInitExt traceCallT1 = true := by decide

theorem callExtTraceFun_T1 :
    callExtTraceFun callInitExt traceCallT1 = callMid1Ext := by
  apply callExt_funext
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; fin_cases x <;> rfl

theorem callExtTraceOk_T2 :
    callExtTraceOk (fun i => i == 1 || i == 2) callMid1EnteredExt traceCallT2 = true := by decide

theorem callExtTraceFun_T2 :
    callExtTraceFun callMid1EnteredExt traceCallT2 = callMid2Ext := by
  apply callExt_funext
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; fin_cases x <;> rfl

theorem callExtTraceOk_T3 :
    callExtTraceOk (fun _ => false) callMid2RetExt traceCallT3 = true := by decide

theorem callExtTraceFun_T3 :
    callExtTraceFun callMid2RetExt traceCallT3 = callDoneExt := by
  apply callExt_funext
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; fin_cases x <;> rfl

theorem callExtTraceOk_T4 :
    callExtTraceOk (fun i => i == 3) callDoneT4Ext traceCallT4 = true := by decide

theorem callExtTraceFun_T4 :
    callExtTraceFun callDoneT4Ext traceCallT4 = callInitExt := by
  apply callExt_funext
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; fin_cases x <;> rfl

/-! ### Section 2: Bit-state predicates, `TwoPhase` / `TwoPhaseClean`, and combinators -/

/-- Whether a vertex of `LowerCoreV Φ` lies in the bit-gadget region. -/
def isBit (Φ : QBF) : LowerCoreV Φ → Prop
  | .inr (.inr _) => True
  | _ => False

/-- Bit `v` is cleanly in canonical matching state `val`. -/
def BitAt (Φ : QBF) (μ : Matching (LowerCoreV Φ)) (v : Fin Φ.qprefix.length) (val : Bool) : Prop :=
  ∀ b : BitV (lowerBitLen Φ v),
    μ.val (.inr (.inr ⟨v, b⟩)) =
      .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val b⟩)

/-- All quantifier bits of `Φ` are cleanly in canonical assignment `a`. -/
def BitsAt (Φ : QBF) (μ : Matching (LowerCoreV Φ)) (a : Fin Φ.qprefix.length → Bool) : Prop :=
  ∀ v, BitAt Φ μ v (a v)

theorem bitsAt_of_eq (Φ : QBF) {μ1 μ2 : Matching (LowerCoreV Φ)}
    {a : Fin Φ.qprefix.length → Bool}
    (heq : ∀ x, isBit Φ x → μ2.val x = μ1.val x) (h : BitsAt Φ μ1 a) :
    BitsAt Φ μ2 a := fun v b => by
  rw [heq (.inr (.inr ⟨v, b⟩)) trivial]
  exact h v b

/-- General 2-phase contract in `lowerHT Φ`: Phase 1 may leave bits in an intermediate state
that Phase 2 restores to `a'` (used for bare `Raw4V` gadgets before `CallV` wrapping). -/
def TwoPhase (Φ : QBF) (R : LowerCoreV Φ → Prop) (ent out caller ret : LowerCoreV Φ)
    (initP : LowerCoreV Φ → LowerCoreV Φ) (a a' : Fin Φ.qprefix.length → Bool) : Prop :=
  ∀ μ : Matching (LowerCoreV Φ), HTAccept (lowerHT Φ) μ →
    μ.val caller = caller →
    (∀ x, R x → μ.val x = initP x) →
    BitsAt Φ μ a →
    ∃ μ1 : Matching (LowerCoreV Φ),
      HTReachable (lowerHT Φ) μ μ1 ∧ HTAccept (lowerHT Φ) μ1 ∧
      μ1.val caller = ent ∧ μ1.val ent = caller ∧ μ1.val out = out ∧
      (∀ z, ¬ R z → ¬ isBit Φ z → z ≠ caller → μ1.val z = μ.val z) ∧
      (∀ μ2 : Matching (LowerCoreV Φ), HTAccept (lowerHT Φ) μ2 →
        μ2.val ent = ent →
        μ2.val out = ret → μ2.val ret = out →
        (∀ x, R x → x ≠ ent → x ≠ out → μ2.val x = μ1.val x) →
        (∀ x, isBit Φ x → μ2.val x = μ1.val x) →
        ∃ μ3 : Matching (LowerCoreV Φ),
          HTReachable (lowerHT Φ) μ2 μ3 ∧ HTAccept (lowerHT Φ) μ3 ∧
          μ3.val ret = ret ∧
          (∀ x, R x → μ3.val x = initP x) ∧
          BitsAt Φ μ3 a' ∧
          (∀ z, ¬ R z → ¬ isBit Φ z → z ≠ ret → μ3.val z = μ2.val z))

/-- Clean 2-phase contract: Phase 1 ALREADY leaves all bits cleanly at `a'`, and Phase 2
restores `R` to `initP` without touching ANY bit vertex (satisfied by every `CallV`-wrapped
gadget and every compiled `Prog` module). -/
def TwoPhaseClean (Φ : QBF) (R : LowerCoreV Φ → Prop) (ent out caller ret : LowerCoreV Φ)
    (initP : LowerCoreV Φ → LowerCoreV Φ) (a a' : Fin Φ.qprefix.length → Bool) : Prop :=
  ∀ μ : Matching (LowerCoreV Φ), HTAccept (lowerHT Φ) μ →
    μ.val caller = caller →
    (∀ x, R x → μ.val x = initP x) →
    BitsAt Φ μ a →
    ∃ μ1 : Matching (LowerCoreV Φ),
      HTReachable (lowerHT Φ) μ μ1 ∧ HTAccept (lowerHT Φ) μ1 ∧
      μ1.val caller = ent ∧ μ1.val ent = caller ∧ μ1.val out = out ∧
      BitsAt Φ μ1 a' ∧
      (∀ z, ¬ R z → ¬ isBit Φ z → z ≠ caller → μ1.val z = μ.val z) ∧
      (∀ μ2 : Matching (LowerCoreV Φ), HTAccept (lowerHT Φ) μ2 →
        μ2.val ent = ent →
        μ2.val out = ret → μ2.val ret = out →
        (∀ x, R x → x ≠ ent → x ≠ out → μ2.val x = μ1.val x) →
        ∃ μ3 : Matching (LowerCoreV Φ),
          HTReachable (lowerHT Φ) μ2 μ3 ∧ HTAccept (lowerHT Φ) μ3 ∧
          μ3.val ret = ret ∧
          (∀ x, R x → μ3.val x = initP x) ∧
          (∀ z, ¬ R z → z ≠ ret → μ3.val z = μ2.val z))

theorem TwoPhaseClean.toTwoPhase (Φ : QBF) {R : LowerCoreV Φ → Prop}
    {ent out caller ret : LowerCoreV Φ} {initP : LowerCoreV Φ → LowerCoreV Φ}
    {a a' : Fin Φ.qprefix.length → Bool}
    (hNotBitR : ∀ x, R x → ¬ isBit Φ x) (hRetNB : ¬ isBit Φ ret)
    (h : TwoPhaseClean Φ R ent out caller ret initP a a') :
    TwoPhase Φ R ent out caller ret initP a a' := by
  intro μ hacc hcal hμ hbits
  rcases h μ hacc hcal hμ hbits with
    ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1bits, h1out, hP2⟩
  refine ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1out, ?_⟩
  intro μ2 hacc2 h2e h2o h2r h2R h2B
  rcases hP2 μ2 hacc2 h2e h2o h2r h2R with ⟨μ3, hR3, hacc3, h3r, h3R, h3out⟩
  refine ⟨μ3, hR3, hacc3, h3r, h3R, ?_, fun z hzR _ hzr => h3out z hzR hzr⟩
  exact bitsAt_of_eq Φ (fun x hx => by
    rw [h3out x (fun hRx => hNotBitR x hRx hx) (fun heq => hRetNB (heq ▸ hx)), h2B x hx]) h1bits

theorem twoPhaseClean_congr (Φ : QBF) {R1 R2 : LowerCoreV Φ → Prop}
    {ent out caller ret : LowerCoreV Φ} {init1 init2 : LowerCoreV Φ → LowerCoreV Φ}
    {a a' : Fin Φ.qprefix.length → Bool}
    (hR : ∀ x, R1 x ↔ R2 x) (hinit : ∀ x, R1 x → init1 x = init2 x)
    (h : TwoPhaseClean Φ R1 ent out caller ret init1 a a') :
    TwoPhaseClean Φ R2 ent out caller ret init2 a a' := by
  intro μ hacc hcal hμ hbits
  rcases h μ hacc hcal (fun x hx => by rw [hμ x ((hR x).mp hx), hinit x hx]) hbits with
    ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1b, h1out, hP2⟩
  refine ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1b,
    fun z hz => h1out z (fun h1 => hz ((hR z).mp h1)), ?_⟩
  intro μ2 hacc2 h2e h2o h2r h2R
  rcases hP2 μ2 hacc2 h2e h2o h2r (fun x hx => h2R x ((hR x).mp hx)) with
    ⟨μ3, hR3, hacc3, h3r, h3R, h3out⟩
  exact ⟨μ3, hR3, hacc3, h3r,
    fun x hx => by rw [h3R x ((hR x).mpr hx), hinit x ((hR x).mpr hx)],
    fun z hz => h3out z (fun h1 => hz ((hR z).mp h1))⟩

/-- Wrap any `TwoPhase` callee `R_cal` inside a `CallV` subgadget `embC`, producing a
`TwoPhaseClean` gadget. Phase 1 runs `T1 → Callee.P1 → T2 → Callee.P2 → T3`;
Phase 2 runs only `T4` (without touching `R_cal` or bits). -/
theorem call_compose (Φ : QBF)
    (embC : CallV → LowerCoreV Φ) (hEmbInj : Function.Injective embC)
    (caller mEnt mOut ret : LowerCoreV Φ)
    (hNodeC : ∀ v : CallV, (lowerHT Φ).node (embC v) = callHTNode embC caller mEnt mOut ret v)
    (R_cal : LowerCoreV Φ → Prop) (initCal : LowerCoreV Φ → LowerCoreV Φ)
    (a a' : Fin Φ.qprefix.length → Bool)
    (hCalEnt : R_cal mEnt) (hCalOut : R_cal mOut) (hEntNeOut : mEnt ≠ mOut)
    (hDisjCR : ∀ v x, R_cal x → embC v ≠ x)
    (hNotBitC : ∀ v, ¬ isBit Φ (embC v)) (hNotBitR : ∀ x, R_cal x → ¬ isBit Φ x)
    (hCallerC : ∀ v, embC v ≠ caller) (hRetC : ∀ v, embC v ≠ ret)
    (hCallerR : ¬ R_cal caller) (hRetR : ¬ R_cal ret)
    (hCallerNB : ¬ isBit Φ caller)
    (hCal : TwoPhase Φ R_cal mEnt mOut (embC (.logic .E)) (embC (.logic .O)) initCal a a') :
    TwoPhaseClean Φ (fun z => (∃ v, embC v = z) ∨ R_cal z)
      (embC (.logic .A)) (embC (.logic .B)) caller ret
      (fun z => if h : ∃ v, embC v = z then embC (callPartner h.choose) else initCal z)
      a a' := by
  let ports : Fin 4 → LowerCoreV Φ := ![caller, mEnt, mOut, ret]
  have hnode_map : ∀ v : CallV,
      (lowerHT Φ).node (embC v) = (callExtNode v).map (callExtEmb embC ports) := by
    intro v; rw [hNodeC v]; exact callHTNode_eq_map embC ports v
  have hinj_T1 : ∀ x y : CallExt, callExtActive (fun i => i == 0) x = true →
      callExtActive (fun i => i == 0) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; subst hy; exact (hCallerC vx hxy).elim
    · simp [callExtActive] at hx; subst hx; exact (hCallerC vy hxy.symm).elim
    · simp [callExtActive] at hx hy; subst hx; subst hy; rfl
  have hinj_T2 : ∀ x y : CallExt, callExtActive (fun i => i == 1 || i == 2) x = true →
      callExtActive (fun i => i == 1 || i == 2) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; rcases hy with rfl | rfl
      · exact (hDisjCR vx mEnt hCalEnt hxy).elim
      · exact (hDisjCR vx mOut hCalOut hxy).elim
    · simp [callExtActive] at hx; rcases hx with rfl | rfl
      · exact (hDisjCR vy mEnt hCalEnt hxy.symm).elim
      · exact (hDisjCR vy mOut hCalOut hxy.symm).elim
    · simp [callExtActive] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact (hEntNeOut hxy).elim
      · exact (hEntNeOut hxy.symm).elim
      · rfl
  have hinj_T3 : ∀ x y : CallExt, callExtActive (fun _ => false) x = true →
      callExtActive (fun _ => false) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy
    · simp [callExtActive] at hx
    · simp [callExtActive] at hx
  have hinj_T4 : ∀ x y : CallExt, callExtActive (fun i => i == 3) x = true →
      callExtActive (fun i => i == 3) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; subst hy; exact (hRetC vx hxy).elim
    · simp [callExtActive] at hx; subst hx; exact (hRetC vy hxy.symm).elim
    · simp [callExtActive] at hx hy; subst hx; subst hy; rfl
  have hinit_split : ∀ (μ : Matching (LowerCoreV Φ)),
      (∀ x, ((∃ v, embC v = x) ∨ R_cal x) →
        μ.val x = if h : ∃ v, embC v = x then embC (callPartner h.choose) else initCal x) →
      (∀ v, μ.val (embC v) = embC (callPartner v)) ∧ (∀ x, R_cal x → μ.val x = initCal x) := by
    intro μ hμ
    refine ⟨fun v => ?_, fun x hx => ?_⟩
    · have h1 := hμ (embC v) (Or.inl ⟨v, rfl⟩)
      have hex : ∃ w, embC w = embC v := ⟨v, rfl⟩
      rw [dif_pos hex] at h1
      rwa [hEmbInj hex.choose_spec] at h1
    · have h1 := hμ x (Or.inr hx)
      have hno : ¬ ∃ v, embC v = x := by rintro ⟨v, hv⟩; exact hDisjCR v x hx hv
      rwa [dif_neg hno] at h1
  intro μ hacc hcaller hμinit hBits
  rcases hinit_split μ hμinit with ⟨hμC, hμCal⟩
  -- Phase 1a: CallV.T1
  have hmatch_T1 : ∀ x : CallExt, callExtActive (fun i => i == 0) x = true →
      μ.val (callExtEmb embC ports x) = callExtEmb embC ports (callInitExt x) := by
    rintro (v | i) hi
    · exact hμC v
    · simp [callExtActive] at hi; subst hi; exact hcaller
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 0) hinj_T1 hnode_map
      traceCallT1 callInitExt callMid1Ext callExtTraceOk_T1 callExtTraceFun_T1
      μ hacc hmatch_T1 with ⟨μ1, hR1, hacc1, hm1, hout1⟩
  have hμ1_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ caller → μ1.val z = μ.val z := by
    intro z hzC hzCal
    apply hout1 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; subst hi; exact hzCal.symm
  -- Phase 1b: Callee Phase 1 (E is single)
  have hE1 : μ1.val (embC (.logic .E)) = embC (.logic .E) := hm1 (.inl (.logic .E)) rfl
  have hCal1 : ∀ x, R_cal x → μ1.val x = initCal x := fun x hx => by
    rw [hμ1_out x (fun v => hDisjCR v x hx) (fun h => hCallerR (h ▸ hx))]
    exact hμCal x hx
  have hBits1 : BitsAt Φ μ1 a := bitsAt_of_eq Φ (fun x hx =>
    hμ1_out x (fun v h => hNotBitC v (h ▸ hx)) (fun h => hCallerNB (h ▸ hx))) hBits
  rcases hCal μ1 hacc1 hE1 hCal1 hBits1 with
    ⟨μ2, hR2, hacc2, h2E, h2mEnt, h2mOut, h2out, hCalPhase2⟩
  -- Phase 1c: CallV.T2
  have hmatch_T2 : ∀ x : CallExt, callExtActive (fun i => i == 1 || i == 2) x = true →
      μ2.val (callExtEmb embC ports x) = callExtEmb embC ports (callMid1EnteredExt x) := by
    rintro (v | i) hi
    · by_cases hvE : v = .logic .E
      · subst hvE; simpa [callExtEmb, callMid1EnteredExt, ports] using h2E
      · have hneE : embC v ≠ embC (.logic .E) := fun h => hvE (hEmbInj h)
        have hprev : μ1.val (embC v) = callExtEmb embC ports (callMid1Ext (.inl v)) := hm1 (.inl v) rfl
        change μ2.val (embC v) = _
        rw [h2out (embC v) (fun h => hDisjCR v _ h rfl) (hNotBitC v) hneE, hprev]
        cases v with
        | logic u => cases u <;> first | exact (hvE rfl).elim | rfl
        | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi
      rcases hi with rfl | rfl
      · simpa [callExtEmb, callMid1EnteredExt, ports] using h2mEnt
      · simpa [callExtEmb, callMid1EnteredExt, ports] using h2mOut
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 1 || i == 2) hinj_T2 hnode_map
      traceCallT2 callMid1EnteredExt callMid2Ext callExtTraceOk_T2 callExtTraceFun_T2
      μ2 hacc2 hmatch_T2 with ⟨μ3, hR3, hacc3, hm3, hout3⟩
  have hμ3_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ mEnt → z ≠ mOut → μ3.val z = μ2.val z := by
    intro z hzC hz1 hz2
    apply hout3 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; rcases hi with rfl | rfl
      · exact hz1.symm
      · exact hz2.symm
  -- Phase 1d: Callee Phase 2 (mEnt single, mOut ↔ O → O single, R_cal restored, bits at a')
  have hmEnt3 : μ3.val mEnt = mEnt := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inr 1) rfl
  have hmOut3 : μ3.val mOut = embC (.logic .O) := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inr 2) rfl
  have hO3 : μ3.val (embC (.logic .O)) = mOut := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inl (.logic .O)) rfl
  rcases hCalPhase2 μ3 hacc3 hmEnt3 hmOut3 hO3
      (fun x hx hne1 hne2 => hμ3_out x (fun v => hDisjCR v x hx) hne1 hne2)
      (fun x hx => hμ3_out x (fun v h => hNotBitC v (h ▸ hx))
        (fun h => hNotBitR mEnt hCalEnt (h ▸ hx))
        (fun h => hNotBitR mOut hCalOut (h ▸ hx))) with
    ⟨μ4, hR4, hacc4, h4O, h4Cal, h4Bits, h4out⟩
  -- Phase 1e: CallV.T3 (O single → caller ↔ A, B single, CallV in callDoneExt)
  have hmatch_T3 : ∀ x : CallExt, callExtActive (fun _ => false) x = true →
      μ4.val (callExtEmb embC ports x) = callExtEmb embC ports (callMid2RetExt x) := by
    rintro (v | i) hi
    · by_cases hvO : v = .logic .O
      · subst hvO; simpa [callExtEmb, callMid2RetExt, ports] using h4O
      · have hneO : embC v ≠ embC (.logic .O) := fun h => hvO (hEmbInj h)
        have hprev : μ3.val (embC v) = callExtEmb embC ports (callMid2Ext (.inl v)) := hm3 (.inl v) rfl
        change μ4.val (embC v) = _
        rw [h4out (embC v) (fun h => hDisjCR v _ h rfl) (hNotBitC v) hneO, hprev]
        cases v with
        | logic u => cases u <;> first | exact (hvO rfl).elim | rfl
        | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun _ => false) hinj_T3 hnode_map
      traceCallT3 callMid2RetExt callDoneExt callExtTraceOk_T3 callExtTraceFun_T3
      μ4 hacc4 hmatch_T3 with ⟨μ5, hR5, hacc5, hm5, hout5⟩
  have hμ5_out : ∀ z, (∀ v, embC v ≠ z) → μ5.val z = μ4.val z := by
    intro z hzC
    apply hout5 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi
  have h5_outside : ∀ z, ¬ ((∃ v, embC v = z) ∨ R_cal z) → ¬ isBit Φ z → z ≠ caller →
      μ5.val z = μ.val z := by
    intro z hzR hzB hzc
    have hzC : ∀ v, embC v ≠ z := fun v h => hzR (Or.inl ⟨v, h⟩)
    have hzCal : ¬ R_cal z := fun h => hzR (Or.inr h)
    rw [hμ5_out z hzC,
        h4out z hzCal hzB (hzC (.logic .O)).symm,
        hμ3_out z hzC (fun h => hzCal (h ▸ hCalEnt)) (fun h => hzCal (h ▸ hCalOut)),
        h2out z hzCal hzB (hzC (.logic .E)).symm,
        hμ1_out z hzC hzc]
  have h5_caller : μ5.val caller = embC (.logic .A) := by
    rw [hμ5_out caller hCallerC,
        h4out caller hCallerR hCallerNB (hCallerC (.logic .O)).symm,
        hμ3_out caller hCallerC (fun h => hCallerR (h ▸ hCalEnt)) (fun h => hCallerR (h ▸ hCalOut)),
        h2out caller hCallerR hCallerNB (hCallerC (.logic .E)).symm]
    exact hm1 (.inr 0) rfl
  have h5_A : μ5.val (embC (.logic .A)) = caller := by
    simpa [callExtEmb, callDoneExt, ports] using hm5 (.inl (.logic .A)) rfl
  have h5_B : μ5.val (embC (.logic .B)) = embC (.logic .B) := by
    simpa [callExtEmb, callDoneExt, ports] using hm5 (.inl (.logic .B)) rfl
  have h5_Cal : ∀ x, R_cal x → μ5.val x = initCal x := fun x hx => by
    rw [hμ5_out x (fun v => hDisjCR v x hx)]; exact h4Cal x hx
  have h5_Bits : BitsAt Φ μ5 a' := bitsAt_of_eq Φ (fun x hx =>
    hμ5_out x (fun v h => hNotBitC v (h ▸ hx))) h4Bits
  refine ⟨μ5, hR1.trans (hR2.trans (hR3.trans (hR4.trans hR5))), hacc5,
    h5_caller, h5_A, h5_B, h5_Bits, h5_outside, ?_⟩
  -- Phase 2: run CallV.T4 only.
  intro μ6 hacc6 h6A h6B h6ret h6R
  have hmatch_T4 : ∀ x : CallExt, callExtActive (fun i => i == 3) x = true →
      μ6.val (callExtEmb embC ports x) = callExtEmb embC ports (callDoneT4Ext x) := by
    rintro (v | i) hi
    · by_cases hvA : v = .logic .A
      · subst hvA; simpa [callExtEmb, callDoneT4Ext, ports] using h6A
      · by_cases hvB : v = .logic .B
        · subst hvB; simpa [callExtEmb, callDoneT4Ext, ports] using h6B
        · have hneA : embC v ≠ embC (.logic .A) := fun h => hvA (hEmbInj h)
          have hneB : embC v ≠ embC (.logic .B) := fun h => hvB (hEmbInj h)
          have hprev : μ5.val (embC v) = callExtEmb embC ports (callDoneExt (.inl v)) := hm5 (.inl v) rfl
          change μ6.val (embC v) = _
          rw [h6R (embC v) (Or.inl ⟨v, rfl⟩) hneA hneB, hprev]
          cases v with
          | logic u => cases u <;> first | exact (hvA rfl).elim | exact (hvB rfl).elim | rfl
          | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi; subst hi
      simpa [callExtEmb, callDoneT4Ext, ports] using h6ret
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 3) hinj_T4 hnode_map
      traceCallT4 callDoneT4Ext callInitExt callExtTraceOk_T4 callExtTraceFun_T4
      μ6 hacc6 hmatch_T4 with ⟨μ7, hR7, hacc7, hm7, hout7⟩
  have hμ7_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ ret → μ7.val z = μ6.val z := by
    intro z hzC hzr
    apply hout7 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; subst hi; exact hzr.symm
  refine ⟨μ7, hR7, hacc7, ?_, ?_, ?_⟩
  · simpa [callExtEmb, callInitExt, ports] using hm7 (.inr 3) rfl
  · rintro z (⟨v, rfl⟩ | hzCal)
    · have hex : ∃ w, embC w = embC v := ⟨v, rfl⟩
      dsimp only; rw [dif_pos hex, hEmbInj hex.choose_spec]
      exact hm7 (.inl v) rfl
    · have hno : ¬ ∃ v, embC v = z := by rintro ⟨v, hv⟩; exact hDisjCR v z hzCal hv
      dsimp only; rw [dif_neg hno, hμ7_out z (fun v => hDisjCR v z hzCal) (fun h => hRetR (h ▸ hzCal)),
          h6R z (Or.inr hzCal) (fun h => hDisjCR (.logic .A) z hzCal h.symm)
            (fun h => hDisjCR (.logic .B) z hzCal h.symm)]
      exact h5_Cal z hzCal
  · intro z hzR hzr
    exact hμ7_out z (fun v h => hzR (Or.inl ⟨v, h⟩)) hzr

/-- Sequentially compose two disjoint `TwoPhaseClean` gadgets `R0` (`a ↦ a1`) and
`R1` (`a1 ↦ a2`), wired directly with `out0` as `R1`'s caller and `ent1` as `R0`'s return. -/
theorem seq_clean_compose (Φ : QBF)
    (R0 R1 : LowerCoreV Φ → Prop)
    (ent0 out0 ent1 out1 caller ret : LowerCoreV Φ)
    (init0 init1 : LowerCoreV Φ → LowerCoreV Φ)
    (a a1 a2 : Fin Φ.qprefix.length → Bool)
    (h0Ent : R0 ent0) (h0Out : R0 out0) (h1Ent : R1 ent1) (h1Out : R1 out1)
    (hDisj : ∀ x, R0 x → ¬ R1 x)
    (hNotBit0 : ∀ x, R0 x → ¬ isBit Φ x) (hNotBit1 : ∀ x, R1 x → ¬ isBit Φ x)
    (hCaller0 : ¬ R0 caller) (hCaller1 : ¬ R1 caller) (hCallerNB : ¬ isBit Φ caller)
    (hRet0 : ¬ R0 ret) (hRet1 : ¬ R1 ret)
    (hG0 : TwoPhaseClean Φ R0 ent0 out0 caller ent1 init0 a a1)
    (hG1 : TwoPhaseClean Φ R1 ent1 out1 out0 ret init1 a1 a2) :
    TwoPhaseClean Φ (fun z => R0 z ∨ R1 z) ent0 out1 caller ret
      (fun z => @ite _ (R0 z) (Classical.propDecidable _) (init0 z) (init1 z))
      a a2 := by
  intro μ hacc hcal hμ hbits
  have hμ0 : ∀ x, R0 x → μ.val x = init0 x := fun x hx => by
    have := hμ x (Or.inl hx); simp [hx] at this; exact this
  have hμ1 : ∀ x, R1 x → μ.val x = init1 x := fun x hx => by
    have hno : ¬ R0 x := fun h => hDisj x h hx
    have := hμ x (Or.inr hx); simp [hno] at this; exact this
  rcases hG0 μ hacc hcal hμ0 hbits with
    ⟨μ1, hR1, hacc1, h1cal, h1ent0, h1out0, h1bits, h1out, hP2_0⟩
  have hμ1_1 : ∀ x, R1 x → μ1.val x = init1 x := fun x hx => by
    rw [h1out x (fun h => hDisj x h hx) (hNotBit1 x hx) (fun h => hCaller1 (h ▸ hx))]
    exact hμ1 x hx
  rcases hG1 μ1 hacc1 h1out0 hμ1_1 h1bits with
    ⟨μ2, hR2, hacc2, h2out0, h2ent1, h2out1, h2bits, h2out, hP2_1⟩
  have hne_cal_out0 : caller ≠ out0 := fun h => hCaller0 (h ▸ h0Out)
  have hne_ent0_out0 : ent0 ≠ out0 := fun h => by
    -- If ent0 = out0, then h1ent0 and h1out0 yield caller = out0, contradicting hne_cal_out0.
    rw [h, h1out0] at h1ent0; exact hne_cal_out0 h1ent0.symm
  have h2cal : μ2.val caller = ent0 := by
    rw [h2out caller hCaller1 hCallerNB hne_cal_out0, h1cal]
  have h2ent0 : μ2.val ent0 = caller := by
    rw [h2out ent0 (hDisj ent0 h0Ent) (hNotBit0 ent0 h0Ent) hne_ent0_out0, h1ent0]
  have h2outside : ∀ z, ¬ (R0 z ∨ R1 z) → ¬ isBit Φ z → z ≠ caller → μ2.val z = μ.val z := by
    intro z hzR hzB hzc
    rw [h2out z (fun h => hzR (Or.inr h)) hzB (fun h => hzR (Or.inl (h ▸ h0Out))),
        h1out z (fun h => hzR (Or.inl h)) hzB hzc]
  refine ⟨μ2, hR1.trans hR2, hacc2, h2cal, h2ent0, h2out1, h2bits, h2outside, ?_⟩
  -- Phase 2: first G0 Phase 2 (ent0 single, out0 ↔ ent1 → ent1 single, R0 restored),
  -- then G1 Phase 2 (ent1 single, out1 ↔ ret → ret single, R1 restored).
  intro μ3 hacc3 h3ent0 h3out1 h3ret h3R
  have h3out0 : μ3.val out0 = ent1 := by
    rw [h3R out0 (Or.inl h0Out) hne_ent0_out0.symm (fun h => hDisj out0 h0Out (h ▸ h1Out))]
    exact h2out0
  have h3ent1 : μ3.val ent1 = out0 := by
    rw [h3R ent1 (Or.inr h1Ent) (fun h => hDisj ent0 h0Ent (h ▸ h1Ent))
        (fun h => by rw [h, h2out1] at h2ent1; exact hDisj out0 h0Out (h2ent1.symm ▸ h1Out))]
    exact h2ent1
  have h3_R0 : ∀ x, R0 x → x ≠ ent0 → x ≠ out0 → μ3.val x = μ1.val x := by
    intro x hx hne1 hne2
    rw [h3R x (Or.inl hx) hne1 (fun h => hDisj x hx (h ▸ h1Out)),
        h2out x (hDisj x hx) (hNotBit0 x hx) hne2]
  rcases hP2_0 μ3 hacc3 h3ent0 h3out0 h3ent1 h3_R0 with
    ⟨μ4, hR4, hacc4, h4ent1, h4R0, h4out⟩
  have h4out1 : μ4.val out1 = ret := by
    rw [h4out out1 (fun h => hDisj out1 h h1Out) (fun h => by
          rw [← h, h2out1] at h2ent1; exact hDisj out0 h0Out (h2ent1.symm ▸ h1Out))]
    exact h3out1
  have h4ret : μ4.val ret = out1 := by
    rw [h4out ret hRet0 (fun h => hRet1 (h ▸ h1Ent))]
    exact h3ret
  have h4_R1 : ∀ x, R1 x → x ≠ ent1 → x ≠ out1 → μ4.val x = μ2.val x := by
    intro x hx hne1 hne2
    rw [h4out x (fun h => hDisj x h hx) hne1,
        h3R x (Or.inr hx) (fun h => hDisj ent0 h0Ent (h ▸ hx)) hne2]
  rcases hP2_1 μ4 hacc4 h4ent1 h4out1 h4ret h4_R1 with
    ⟨μ5, hR5, hacc5, h5ret, h5R1, h5out⟩
  refine ⟨μ5, hR4.trans hR5, hacc5, h5ret, ?_, ?_⟩
  · rintro z (hz0 | hz1)
    · simp only [hz0, ↓reduceIte]
      rw [h5out z (hDisj z hz0) (fun h => hRet0 (h ▸ hz0)), h4R0 z hz0]
    · have hno : ¬ R0 z := fun h => hDisj z h hz1
      simp only [hno, ↓reduceIte]
      exact h5R1 z hz1
  · intro z hzR hzr
    rw [h5out z (fun h => hzR (Or.inr h)) hzr,
        h4out z (fun h => hzR (Or.inl h)) (fun h => hzR (Or.inr (h ▸ h1Ent)))]
/-! ### Section 3a: 2-vertex bridge, region widening, and shared-callee `CallV` execution -/

/-- A 2-vertex bridge `(u, v)` (`u ↔ v` at rest) satisfies `TwoPhaseClean` with no bit changes. -/
theorem pair_twoPhaseClean (Φ : QBF) (u v caller ret : LowerCoreV Φ)
    (a : Fin Φ.qprefix.length → Bool)
    (huv : u ≠ v)
    (hNotBitU : ¬ isBit Φ u) (hNotBitV : ¬ isBit Φ v) (hNotBitCal : ¬ isBit Φ caller)
    (huStep : ((lowerHT Φ).node u).si = some caller ∧ v ∈ ((lowerHT Φ).node u).outs ∨
              ((lowerHT Φ).node u).wi = some caller ∧ ((lowerHT Φ).node u).hi = some v)
    (hvStep : ((lowerHT Φ).node v).si = some u ∧ ret ∈ ((lowerHT Φ).node v).outs ∨
              ((lowerHT Φ).node v).wi = some u ∧ ((lowerHT Φ).node v).hi = some ret) :
    TwoPhaseClean Φ (fun z => z = u ∨ z = v) u v caller ret
      (fun z => if z = u then v else u) a a := by
  intro μ hacc hcal hμ hbits
  have hμu : μ.val u = v := by simpa using hμ u (Or.inl rfl)
  have hstep1 : ∃ μ1, HTStep (lowerHT Φ) μ μ1 ∧
      μ1.val caller = u ∧ μ1.val u = caller ∧ μ1.val v = v ∧
      (∀ z, z ≠ caller → z ≠ u → z ≠ v → μ1.val z = μ.val z) := by
    rcases huStep with ⟨hsi, hout⟩ | ⟨hwi, hhi⟩
    · simpa [hμu] using ht_step_si (lowerHT Φ) hacc hcal hsi (by rwa [hμu])
    · simpa [hμu] using ht_step_wi (lowerHT Φ) hacc hcal hwi (by rwa [hμu])
  rcases hstep1 with ⟨μ1, hs1, h1c, h1u, h1v, h1out⟩
  have hacc1 : HTAccept (lowerHT Φ) μ1 := ht_accept_step (lowerHT Φ) hs1
  have h1bits : BitsAt Φ μ1 a := bitsAt_of_eq Φ (fun x hx =>
    h1out x (fun h => hNotBitCal (h ▸ hx)) (fun h => hNotBitU (h ▸ hx))
      (fun h => hNotBitV (h ▸ hx))) hbits
  refine ⟨μ1, .single hs1, hacc1, h1c, h1u, h1v, h1bits,
    fun z hz _ hzc => h1out z hzc (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)), ?_⟩
  intro μ2 hacc2 h2u h2v _h2r _h2R
  have hstep2 : ∃ μ3, HTStep (lowerHT Φ) μ2 μ3 ∧
      μ3.val u = v ∧ μ3.val v = u ∧ μ3.val ret = ret ∧
      (∀ z, z ≠ u → z ≠ v → z ≠ ret → μ3.val z = μ2.val z) := by
    rcases hvStep with ⟨hsi, hout⟩ | ⟨hwi, hhi⟩
    · simpa [h2v] using ht_step_si (lowerHT Φ) hacc2 h2u hsi (by rwa [h2v])
    · simpa [h2v] using ht_step_wi (lowerHT Φ) hacc2 h2u hwi (by rwa [h2v])
  rcases hstep2 with ⟨μ3, hs2, h3u, h3v, h3r, h3out⟩
  refine ⟨μ3, .single hs2, ht_accept_step (lowerHT Φ) hs2, h3r, ?_, ?_⟩
  · rintro z (rfl | rfl)
    · simpa using h3u
    · simpa [huv.symm] using h3v
  · intro z hz hzr
    exact h3out z (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)) hzr

/-- Widen a `TwoPhaseClean` contract from region `R` to `R ∪ R_idle` for a disjoint untouched
region `R_idle` (used for the untaken branch of `.choice`). -/
theorem twoPhaseClean_widen (Φ : QBF)
    (R R_idle : LowerCoreV Φ → Prop)
    (ent out caller ret : LowerCoreV Φ)
    (initR initIdle : LowerCoreV Φ → LowerCoreV Φ)
    (a a' : Fin Φ.qprefix.length → Bool)
    (hDisj : ∀ x, R x → ¬ R_idle x)
    (hEnt : R ent) (hOut : R out)
    (hNotBitIdle : ∀ x, R_idle x → ¬ isBit Φ x)
    (hCalIdle : ¬ R_idle caller) (hRetIdle : ¬ R_idle ret)
    (hG : TwoPhaseClean Φ R ent out caller ret initR a a') :
    TwoPhaseClean Φ (fun z => R z ∨ R_idle z) ent out caller ret
      (fun z => @ite _ (R z) (Classical.propDecidable _) (initR z) (initIdle z)) a a' := by
  intro μ hacc hcal hμ hbits
  have hμR : ∀ x, R x → μ.val x = initR x := fun x hx => by
    have := hμ x (Or.inl hx); simp [hx] at this; exact this
  have hμI : ∀ x, R_idle x → μ.val x = initIdle x := fun x hx => by
    have hno : ¬ R x := fun h => hDisj x h hx
    have := hμ x (Or.inr hx); simp [hno] at this; exact this
  rcases hG μ hacc hcal hμR hbits with
    ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1b, h1out, hP2⟩
  refine ⟨μ1, hR1, hacc1, h1c, h1e, h1o, h1b,
    fun z hz hzB hzc => h1out z (fun h => hz (Or.inl h)) hzB hzc, ?_⟩
  intro μ2 hacc2 h2e h2o h2r h2R
  rcases hP2 μ2 hacc2 h2e h2o h2r (fun x hx => h2R x (Or.inl hx)) with
    ⟨μ3, hR3, hacc3, h3r, h3R, h3out⟩
  refine ⟨μ3, hR3, hacc3, h3r, ?_, fun z hz hzr => h3out z (fun h => hz (Or.inl h)) hzr⟩
  rintro z (hzR | hzI)
  · simp only [hzR, ↓reduceIte]; exact h3R z hzR
  · have hno : ¬ R z := fun h => hDisj z h hzI
    simp only [hno, ↓reduceIte]
    rw [h3out z hno (fun h => hRetIdle (h ▸ hzI)),
        h2R z (Or.inr hzI) (fun h => hDisj ent hEnt (h ▸ hzI)) (fun h => hDisj out hOut (h ▸ hzI)),
        h1out z hno (hNotBitIdle z hzI) (fun h => hCalIdle (h ▸ hzI)),
        hμI z hzI]

/-- Run a `CallV` (`embC`) whose callee `R_cal` is restored by the end of Phase 1, and whose
Phase 2 (`CallV.T4`) touches only `range embC ∪ {ret}` and requires agreement only on `range embC`.
This allows `forallVar`'s `c1` and `c3` to share the dispatcher + `cb` + `body` region cleanly. -/
theorem call_run_and_T4 (Φ : QBF)
    (embC : CallV → LowerCoreV Φ) (hEmbInj : Function.Injective embC)
    (caller mEnt mOut ret : LowerCoreV Φ)
    (hNodeC : ∀ v : CallV, (lowerHT Φ).node (embC v) = callHTNode embC caller mEnt mOut ret v)
    (R_cal : LowerCoreV Φ → Prop) (initCal : LowerCoreV Φ → LowerCoreV Φ)
    (a a' : Fin Φ.qprefix.length → Bool)
    (hCalEnt : R_cal mEnt) (hCalOut : R_cal mOut) (hEntNeOut : mEnt ≠ mOut)
    (hDisjCR : ∀ v x, R_cal x → embC v ≠ x)
    (hNotBitC : ∀ v, ¬ isBit Φ (embC v)) (hNotBitR : ∀ x, R_cal x → ¬ isBit Φ x)
    (hCallerC : ∀ v, embC v ≠ caller) (hRetC : ∀ v, embC v ≠ ret)
    (hCallerR : ¬ R_cal caller) (hCallerNB : ¬ isBit Φ caller)
    (hCal : TwoPhase Φ R_cal mEnt mOut (embC (.logic .E)) (embC (.logic .O)) initCal a a')
    (μ : Matching (LowerCoreV Φ)) (hacc : HTAccept (lowerHT Φ) μ)
    (hcaller : μ.val caller = caller)
    (hμC : ∀ v, μ.val (embC v) = embC (callPartner v))
    (hμCal : ∀ x, R_cal x → μ.val x = initCal x)
    (hBits : BitsAt Φ μ a) :
    ∃ μ5 : Matching (LowerCoreV Φ),
      HTReachable (lowerHT Φ) μ μ5 ∧ HTAccept (lowerHT Φ) μ5 ∧
      μ5.val caller = embC (.logic .A) ∧ μ5.val (embC (.logic .A)) = caller ∧
      μ5.val (embC (.logic .B)) = embC (.logic .B) ∧
      (∀ x, R_cal x → μ5.val x = initCal x) ∧
      BitsAt Φ μ5 a' ∧
      (∀ z, (∀ v, embC v ≠ z) → ¬ R_cal z → ¬ isBit Φ z → z ≠ caller → μ5.val z = μ.val z) ∧
      (∀ μ6 : Matching (LowerCoreV Φ), HTAccept (lowerHT Φ) μ6 →
        μ6.val (embC (.logic .A)) = embC (.logic .A) →
        μ6.val (embC (.logic .B)) = ret → μ6.val ret = embC (.logic .B) →
        (∀ v, v ≠ .logic .A → v ≠ .logic .B → μ6.val (embC v) = μ5.val (embC v)) →
        ∃ μ7 : Matching (LowerCoreV Φ),
          HTReachable (lowerHT Φ) μ6 μ7 ∧ HTAccept (lowerHT Φ) μ7 ∧
          μ7.val ret = ret ∧
          (∀ v, μ7.val (embC v) = embC (callPartner v)) ∧
          (∀ z, (∀ v, embC v ≠ z) → z ≠ ret → μ7.val z = μ6.val z)) := by
  let ports : Fin 4 → LowerCoreV Φ := ![caller, mEnt, mOut, ret]
  have hnode_map : ∀ v : CallV,
      (lowerHT Φ).node (embC v) = (callExtNode v).map (callExtEmb embC ports) := by
    intro v; rw [hNodeC v]; exact callHTNode_eq_map embC ports v
  have hinj_T1 : ∀ x y : CallExt, callExtActive (fun i => i == 0) x = true →
      callExtActive (fun i => i == 0) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; subst hy; exact (hCallerC vx hxy).elim
    · simp [callExtActive] at hx; subst hx; exact (hCallerC vy hxy.symm).elim
    · simp [callExtActive] at hx hy; subst hx; subst hy; rfl
  have hinj_T2 : ∀ x y : CallExt, callExtActive (fun i => i == 1 || i == 2) x = true →
      callExtActive (fun i => i == 1 || i == 2) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; rcases hy with rfl | rfl
      · exact (hDisjCR vx mEnt hCalEnt hxy).elim
      · exact (hDisjCR vx mOut hCalOut hxy).elim
    · simp [callExtActive] at hx; rcases hx with rfl | rfl
      · exact (hDisjCR vy mEnt hCalEnt hxy.symm).elim
      · exact (hDisjCR vy mOut hCalOut hxy.symm).elim
    · simp [callExtActive] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact (hEntNeOut hxy).elim
      · exact (hEntNeOut hxy.symm).elim
      · rfl
  have hinj_T3 : ∀ x y : CallExt, callExtActive (fun _ => false) x = true →
      callExtActive (fun _ => false) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy
    · simp [callExtActive] at hx
    · simp [callExtActive] at hx
  have hinj_T4 : ∀ x y : CallExt, callExtActive (fun i => i == 3) x = true →
      callExtActive (fun i => i == 3) y = true →
      callExtEmb embC ports x = callExtEmb embC ports y → x = y := by
    rintro (vx | ix) (vy | iy) hx hy hxy
    · exact congrArg Sum.inl (hEmbInj hxy)
    · simp [callExtActive] at hy; subst hy; exact (hRetC vx hxy).elim
    · simp [callExtActive] at hx; subst hx; exact (hRetC vy hxy.symm).elim
    · simp [callExtActive] at hx hy; subst hx; subst hy; rfl
  -- T1
  have hmatch_T1 : ∀ x : CallExt, callExtActive (fun i => i == 0) x = true →
      μ.val (callExtEmb embC ports x) = callExtEmb embC ports (callInitExt x) := by
    rintro (v | i) hi
    · exact hμC v
    · simp [callExtActive] at hi; subst hi; exact hcaller
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 0) hinj_T1 hnode_map
      traceCallT1 callInitExt callMid1Ext callExtTraceOk_T1 callExtTraceFun_T1
      μ hacc hmatch_T1 with ⟨μ1, hR1, hacc1, hm1, hout1⟩
  have hμ1_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ caller → μ1.val z = μ.val z := by
    intro z hzC hzCal
    apply hout1 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; subst hi; exact hzCal.symm
  -- Callee P1
  have hE1 : μ1.val (embC (.logic .E)) = embC (.logic .E) := hm1 (.inl (.logic .E)) rfl
  have hCal1 : ∀ x, R_cal x → μ1.val x = initCal x := fun x hx => by
    rw [hμ1_out x (fun v => hDisjCR v x hx) (fun h => hCallerR (h ▸ hx))]
    exact hμCal x hx
  have hBits1 : BitsAt Φ μ1 a := bitsAt_of_eq Φ (fun x hx =>
    hμ1_out x (fun v h => hNotBitC v (h ▸ hx)) (fun h => hCallerNB (h ▸ hx))) hBits
  rcases hCal μ1 hacc1 hE1 hCal1 hBits1 with
    ⟨μ2, hR2, hacc2, h2E, h2mEnt, h2mOut, h2out, hCalPhase2⟩
  -- T2
  have hmatch_T2 : ∀ x : CallExt, callExtActive (fun i => i == 1 || i == 2) x = true →
      μ2.val (callExtEmb embC ports x) = callExtEmb embC ports (callMid1EnteredExt x) := by
    rintro (v | i) hi
    · by_cases hvE : v = .logic .E
      · subst hvE; simpa [callExtEmb, callMid1EnteredExt, ports] using h2E
      · have hneE : embC v ≠ embC (.logic .E) := fun h => hvE (hEmbInj h)
        have hprev : μ1.val (embC v) = callExtEmb embC ports (callMid1Ext (.inl v)) := hm1 (.inl v) rfl
        change μ2.val (embC v) = _
        rw [h2out (embC v) (fun h => hDisjCR v _ h rfl) (hNotBitC v) hneE, hprev]
        cases v with
        | logic u => cases u <;> first | exact (hvE rfl).elim | rfl
        | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi
      rcases hi with rfl | rfl
      · simpa [callExtEmb, callMid1EnteredExt, ports] using h2mEnt
      · simpa [callExtEmb, callMid1EnteredExt, ports] using h2mOut
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 1 || i == 2) hinj_T2 hnode_map
      traceCallT2 callMid1EnteredExt callMid2Ext callExtTraceOk_T2 callExtTraceFun_T2
      μ2 hacc2 hmatch_T2 with ⟨μ3, hR3, hacc3, hm3, hout3⟩
  have hμ3_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ mEnt → z ≠ mOut → μ3.val z = μ2.val z := by
    intro z hzC hz1 hz2
    apply hout3 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; rcases hi with rfl | rfl
      · exact hz1.symm
      · exact hz2.symm
  -- Callee P2
  have hmEnt3 : μ3.val mEnt = mEnt := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inr 1) rfl
  have hmOut3 : μ3.val mOut = embC (.logic .O) := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inr 2) rfl
  have hO3 : μ3.val (embC (.logic .O)) = mOut := by
    simpa [callExtEmb, callMid2Ext, ports] using hm3 (.inl (.logic .O)) rfl
  rcases hCalPhase2 μ3 hacc3 hmEnt3 hmOut3 hO3
      (fun x hx hne1 hne2 => hμ3_out x (fun v => hDisjCR v x hx) hne1 hne2)
      (fun x hx => hμ3_out x (fun v h => hNotBitC v (h ▸ hx))
        (fun h => hNotBitR mEnt hCalEnt (h ▸ hx))
        (fun h => hNotBitR mOut hCalOut (h ▸ hx))) with
    ⟨μ4, hR4, hacc4, h4O, h4Cal, h4Bits, h4out⟩
  -- T3
  have hmatch_T3 : ∀ x : CallExt, callExtActive (fun _ => false) x = true →
      μ4.val (callExtEmb embC ports x) = callExtEmb embC ports (callMid2RetExt x) := by
    rintro (v | i) hi
    · by_cases hvO : v = .logic .O
      · subst hvO; simpa [callExtEmb, callMid2RetExt, ports] using h4O
      · have hneO : embC v ≠ embC (.logic .O) := fun h => hvO (hEmbInj h)
        have hprev : μ3.val (embC v) = callExtEmb embC ports (callMid2Ext (.inl v)) := hm3 (.inl v) rfl
        change μ4.val (embC v) = _
        rw [h4out (embC v) (fun h => hDisjCR v _ h rfl) (hNotBitC v) hneO, hprev]
        cases v with
        | logic u => cases u <;> first | exact (hvO rfl).elim | rfl
        | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun _ => false) hinj_T3 hnode_map
      traceCallT3 callMid2RetExt callDoneExt callExtTraceOk_T3 callExtTraceFun_T3
      μ4 hacc4 hmatch_T3 with ⟨μ5, hR5, hacc5, hm5, hout5⟩
  have hμ5_out : ∀ z, (∀ v, embC v ≠ z) → μ5.val z = μ4.val z := by
    intro z hzC
    apply hout5 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi
  have h5_outside : ∀ z, (∀ v, embC v ≠ z) → ¬ R_cal z → ¬ isBit Φ z → z ≠ caller →
      μ5.val z = μ.val z := by
    intro z hzC hzCal hzB hzc
    rw [hμ5_out z hzC,
        h4out z hzCal hzB (hzC (.logic .O)).symm,
        hμ3_out z hzC (fun h => hzCal (h ▸ hCalEnt)) (fun h => hzCal (h ▸ hCalOut)),
        h2out z hzCal hzB (hzC (.logic .E)).symm,
        hμ1_out z hzC hzc]
  have h5_caller : μ5.val caller = embC (.logic .A) := by
    rw [hμ5_out caller hCallerC,
        h4out caller hCallerR hCallerNB (hCallerC (.logic .O)).symm,
        hμ3_out caller hCallerC (fun h => hCallerR (h ▸ hCalEnt)) (fun h => hCallerR (h ▸ hCalOut)),
        h2out caller hCallerR hCallerNB (hCallerC (.logic .E)).symm]
    exact hm1 (.inr 0) rfl
  have h5_A : μ5.val (embC (.logic .A)) = caller := by
    simpa [callExtEmb, callDoneExt, ports] using hm5 (.inl (.logic .A)) rfl
  have h5_B : μ5.val (embC (.logic .B)) = embC (.logic .B) := by
    simpa [callExtEmb, callDoneExt, ports] using hm5 (.inl (.logic .B)) rfl
  have h5_Cal : ∀ x, R_cal x → μ5.val x = initCal x := fun x hx => by
    rw [hμ5_out x (fun v => hDisjCR v x hx)]; exact h4Cal x hx
  have h5_Bits : BitsAt Φ μ5 a' := bitsAt_of_eq Φ (fun x hx =>
    hμ5_out x (fun v h => hNotBitC v (h ▸ hx))) h4Bits
  refine ⟨μ5, hR1.trans (hR2.trans (hR3.trans (hR4.trans hR5))), hacc5,
    h5_caller, h5_A, h5_B, h5_Cal, h5_Bits, h5_outside, ?_⟩
  -- Phase 2: run T4 only.
  intro μ6 hacc6 h6A h6B h6ret h6C
  have hmatch_T4 : ∀ x : CallExt, callExtActive (fun i => i == 3) x = true →
      μ6.val (callExtEmb embC ports x) = callExtEmb embC ports (callDoneT4Ext x) := by
    rintro (v | i) hi
    · by_cases hvA : v = .logic .A
      · subst hvA; simpa [callExtEmb, callDoneT4Ext, ports] using h6A
      · by_cases hvB : v = .logic .B
        · subst hvB; simpa [callExtEmb, callDoneT4Ext, ports] using h6B
        · have hprev : μ5.val (embC v) = callExtEmb embC ports (callDoneExt (.inl v)) := hm5 (.inl v) rfl
          change μ6.val (embC v) = _
          rw [h6C v hvA hvB, hprev]
          cases v with
          | logic u => cases u <;> first | exact (hvA rfl).elim | exact (hvB rfl).elim | rfl
          | so _ | sg _ | sr _ => rfl
    · simp [callExtActive] at hi; subst hi
      simpa [callExtEmb, callDoneT4Ext, ports] using h6ret
  rcases lift_callExtTrace (lowerHT Φ) embC ports (fun i => i == 3) hinj_T4 hnode_map
      traceCallT4 callDoneT4Ext callInitExt callExtTraceOk_T4 callExtTraceFun_T4
      μ6 hacc6 hmatch_T4 with ⟨μ7, hR7, hacc7, hm7, hout7⟩
  have hμ7_out : ∀ z, (∀ v, embC v ≠ z) → z ≠ ret → μ7.val z = μ6.val z := by
    intro z hzC hzr
    apply hout7 z
    rintro (v | i) hi
    · exact hzC v
    · simp [callExtActive] at hi; subst hi; exact hzr.symm
  exact ⟨μ7, hR7, hacc7,
    by simpa [callExtEmb, callInitExt, ports] using hm7 (.inr 3) rfl,
    fun v => hm7 (.inl v) rfl,
    hμ7_out⟩
/-! ### Section 3b: Bit-ring walk and `Raw4V` `TwoPhase` lemmas (`r0`, `r1`, `f01`, `f10`) -/

abbrev bitCore (Φ : QBF) (v : Fin Φ.qprefix.length) (b : BitV (lowerBitLen Φ v)) : LowerCoreV Φ :=
  .inr (.inr ⟨v, b⟩)

def compBitRing (Φ : QBF) (v : Fin Φ.qprefix.length) (i : ℕ) : LowerCoreV Φ :=
  bitCore Φ v (.ring (ringFin (by have := lowerBitLen_ge_six Φ v; omega) i))

theorem compBitRing_eq_of_mod (Φ : QBF) (v : Fin Φ.qprefix.length) {i j : ℕ}
    (h : i % lowerBitLen Φ v = j % lowerBitLen Φ v) :
    compBitRing Φ v i = compBitRing Φ v j := by
  simp [compBitRing, bitCore, ringFin, h]

theorem compBitRing_ne_of_lt (Φ : QBF) (v : Fin Φ.qprefix.length) {i j : ℕ}
    (hi : i < lowerBitLen Φ v) (hj : j < lowerBitLen Φ v) (hne : i ≠ j) :
    compBitRing Φ v i ≠ compBitRing Φ v j := by
  intro heq
  simp only [compBitRing, bitCore, ringFin, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    BitV.ring.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
  exact hne heq

/-- Every ring vertex `i` with `2 ≤ i < L` has `si = B(i+1)` and `B(i-1) ∈ outs`. -/
theorem bitHTNode_ring_si_outs (Φ : QBF) (v : Fin Φ.qprefix.length) {i : ℕ}
    (hge : 2 ≤ i) (hlt : i < lowerBitLen Φ v) :
    ((lowerHT Φ).node (compBitRing Φ v i)).si = some (compBitRing Φ v (i + 1)) ∧
    compBitRing Φ v (i - 1) ∈ ((lowerHT Φ).node (compBitRing Φ v i)).outs := by
  have hL : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hne0 : i ≠ 0 := by omega
  have hne1 : i ≠ 1 := by omega
  have hmod_i : i % lowerBitLen Φ v = i := Nat.mod_eq_of_lt hlt
  have hmod_prev : (i + lowerBitLen Φ v - 1) % lowerBitLen Φ v = (i - 1) % lowerBitLen Φ v := by
    have h1 : i + lowerBitLen Φ v - 1 = (i - 1) + lowerBitLen Φ v := by omega
    rw [h1, Nat.add_mod_right]
  change (bitHTNode Φ v (.ring (ringFin _ i))).si = some (compBitRing Φ v (i + 1)) ∧
    compBitRing Φ v (i - 1) ∈ (bitHTNode Φ v (.ring (ringFin _ i))).outs
  unfold bitHTNode
  dsimp only [ringFin]
  simp only [hmod_i, hne0, hne1, ↓reduceIte]
  by_cases h3 : 3 ≤ i ∧ (i - 3) / 4 < (lowerBitReads Φ v).length
  · rw [dif_pos h3]
    split_ifs <;> exact ⟨rfl, by simp [HTNode.outs, optToList, compBitRing, bitCore, ringFin]⟩
  · rw [dif_neg h3]
    refine ⟨rfl, ?_⟩
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false]
    exact (compBitRing_eq_of_mod Φ v hmod_prev).symm

/-- Downward cascade along `m` consecutive matched pairs on the ring of bit `v`:
from `B(base + 2*m)` single and `B(base + 2*t + 1) ↔ B(base + 2*t)` for all `t < m`,
reach `B(base)` single and `B(base + 2*t + 1) ↔ B(base + 2*t + 2)` for all `t < m`,
leaving all vertices outside `{B(j) | base ≤ j ≤ base + 2*m}` untouched. -/
theorem bit_ring_walk_down (Φ : QBF) (v : Fin Φ.qprefix.length)
    (base : ℕ) (hbase : 1 ≤ base) :
    ∀ (m : ℕ), base + 2 * m ≤ lowerBitLen Φ v →
    ∀ (μ : Matching (LowerCoreV Φ)), HTAccept (lowerHT Φ) μ →
      μ.val (compBitRing Φ v (base + 2 * m)) = compBitRing Φ v (base + 2 * m) →
      (∀ t < m, μ.val (compBitRing Φ v (base + 2 * t + 1)) = compBitRing Φ v (base + 2 * t)) →
      ∃ μ' : Matching (LowerCoreV Φ),
        HTReachable (lowerHT Φ) μ μ' ∧ HTAccept (lowerHT Φ) μ' ∧
        μ'.val (compBitRing Φ v base) = compBitRing Φ v base ∧
        (∀ t < m,
          μ'.val (compBitRing Φ v (base + 2 * t + 1)) = compBitRing Φ v (base + 2 * t + 2) ∧
          μ'.val (compBitRing Φ v (base + 2 * t + 2)) = compBitRing Φ v (base + 2 * t + 1)) ∧
        (∀ z : LowerCoreV Φ,
          (∀ j, base ≤ j → j ≤ base + 2 * m → z ≠ compBitRing Φ v j) →
          μ'.val z = μ.val z) := by
  intro m
  induction m with
  | zero =>
      intro _ μ hacc hsing _
      exact ⟨μ, .refl, hacc, by simpa using hsing, fun _ ht => (Nat.not_lt_zero _ ht).elim,
        fun _ _ => rfl⟩
  | succ m ih =>
      intro hle μ hacc hsing hpairs
      have hL : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
      have hmid_ge : 2 ≤ base + 2 * m + 1 := by omega
      have hmid_lt : base + 2 * m + 1 < lowerBitLen Φ v := by omega
      have hnode := bitHTNode_ring_si_outs Φ v hmid_ge hmid_lt
      have hpair_top : μ.val (compBitRing Φ v (base + 2 * m + 1)) = compBitRing Φ v (base + 2 * m) :=
        hpairs m (Nat.lt_succ_self m)
      have hsi_top : ((lowerHT Φ).node (compBitRing Φ v (base + 2 * m + 1))).si =
          some (compBitRing Φ v (base + 2 * (m + 1))) := by
        simpa [Nat.mul_add, Nat.add_assoc] using hnode.1
      have hout_top : μ.val (compBitRing Φ v (base + 2 * m + 1)) ∈
          ((lowerHT Φ).node (compBitRing Φ v (base + 2 * m + 1))).outs := by
        rw [hpair_top]; simpa using hnode.2
      rcases ht_step_si (lowerHT Φ) hacc hsing hsi_top hout_top with
        ⟨μ1, hstep1, h1top, h1mid, h1prev, h1other⟩
      rw [hpair_top] at h1prev h1other
      have hacc1 : HTAccept (lowerHT Φ) μ1 := ht_accept_step (lowerHT Φ) hstep1
      have hmod_ne : ∀ j, base ≤ j → j < base + 2 * m →
          compBitRing Φ v j ≠ compBitRing Φ v (base + 2 * (m + 1)) ∧
          compBitRing Φ v j ≠ compBitRing Φ v (base + 2 * m + 1) ∧
          compBitRing Φ v j ≠ compBitRing Φ v (base + 2 * m) := by
        intro j hj1 hj2
        refine ⟨?_, compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega),
          compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)⟩
        by_cases htopL : base + 2 * (m + 1) = lowerBitLen Φ v
        · rw [htopL, compBitRing_eq_of_mod Φ v (by simp : lowerBitLen Φ v % lowerBitLen Φ v = 0 % lowerBitLen Φ v)]
          exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
        · exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
      have hpairs1 : ∀ t < m,
          μ1.val (compBitRing Φ v (base + 2 * t + 1)) = compBitRing Φ v (base + 2 * t) := by
        intro t ht
        have hne := hmod_ne (base + 2 * t + 1) (by omega) (by omega)
        rw [h1other _ hne.1 hne.2.1 hne.2.2]
        exact hpairs t (Nat.lt_succ_of_lt ht)
      rcases ih (by omega) μ1 hacc1 h1prev hpairs1 with
        ⟨μ', hR', hacc', hsing', hpairs', hout'⟩
      have hne_top_range : ∀ j, base ≤ j → j ≤ base + 2 * m →
          compBitRing Φ v (base + 2 * (m + 1)) ≠ compBitRing Φ v j ∧
          compBitRing Φ v (base + 2 * m + 1) ≠ compBitRing Φ v j := by
        intro j hj1 hj2
        refine ⟨?_, compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)⟩
        by_cases htopL : base + 2 * (m + 1) = lowerBitLen Φ v
        · rw [htopL, compBitRing_eq_of_mod Φ v (by simp : lowerBitLen Φ v % lowerBitLen Φ v = 0 % lowerBitLen Φ v)]
          exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
        · exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
      refine ⟨μ', .head hstep1 hR', hacc', hsing', ?_, ?_⟩
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
        · exact hpairs' t ht'
        · refine ⟨?_, ?_⟩
          · rw [hout' _ (fun j h1 h2 => (hne_top_range j h1 h2).2)]
            simpa [Nat.mul_add, Nat.add_assoc] using h1mid
          · have htop_eq : base + 2 * t + 2 = base + 2 * (t + 1) := by omega
            rw [htop_eq, hout' _ (fun j h1 h2 => (hne_top_range j h1 h2).1)]
            exact h1top
      · intro z hz
        rw [hout' z (fun j h1 h2 => hz j h1 (by omega))]
        exact h1other z (hz (base + 2 * (m + 1)) (by omega) le_rfl)
          (hz (base + 2 * m + 1) (by omega) (by omega))
          (hz (base + 2 * m) (by omega) (by omega))

/-- Semantics of a single port `(v, kind)` on bit assignment `a ↦ a'`. -/
def PortStep (n : ℕ) (v : Fin n) (kind : PortKind) (a a' : Fin n → Bool) : Prop :=
  match kind with
  | .r0  => a v = false ∧ a' = a
  | .r1  => a v = true  ∧ a' = a
  | .f01 => a v = false ∧ a' = Function.update a v true
  | .f10 => a v = true  ∧ a' = Function.update a v false

/-- `TwoPhase` lemma for `Raw4V` on read ports `.r0` and `.r1` (3 steps forward, 3 steps back). -/
theorem raw4_twoPhase_read (Φ : QBF) (v : Fin Φ.qprefix.length)
    (pol : Bool) (slot : ℕ)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v (if pol then .r1 else .r0) slot = some f)
    (cE cO : LowerCoreV Φ)
    (hRawNode : ∀ r : Raw4V, (lowerHT Φ).node (.inr (.inl (f r))) =
      raw4HTNode (fun r => .inr (.inl (f r))) cE cO
        (bitCore Φ v (lowerPortTargets Φ v (if pol then .r1 else .r0) slot).1)
        (bitCore Φ v (lowerPortTargets Φ v (if pol then .r1 else .r0) slot).2) r)
    (hNotBitE : ¬ isBit Φ cE) (hNotBitO : ¬ isBit Φ cO)
    (hDisjE : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cE)
    (hDisjO : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cO)
    (a : Fin Φ.qprefix.length → Bool) (hval : a v = pol) :
    TwoPhase Φ (fun z => ∃ r : Raw4V, .inr (.inl (f r)) = z)
      (.inr (.inl (f .ent))) (.inr (.inl (f .out))) cE cO
      (fun z => if h : ∃ r, .inr (.inl (f r)) = z then .inr (.inl (f (raw4Partner h.choose))) else z)
      a a := by
  let kind : PortKind := if pol then .r1 else .r0
  have hEmbInj : Function.Injective (fun r : Raw4V => (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ)) := by
    intro r1 r2 h
    exact lowerPortLookup_injective (lowerCompileProg Φ) v kind slot f hf
      (Sum.inl.inj (Sum.inr.inj h))
  have hmem : (v, kind, slot) ∈ progPorts (lowerCompileProg Φ) :=
    (lowerPortLookup_isSome_iff _ v kind slot).mp (by simp [kind, hf])
  have hspec := (mem_progPorts_compileProg_iff Φ v kind slot).mp hmem
  have hLdef : lowerBitLen Φ v = 4 * (lowerBitReads Φ v).length + 6 := rfl
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hLeven : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  -- Extract slot bound and exact bit-node slots for (tv, tu)
  let iV : ℕ := if pol then 4 * slot + 5 else 4 * slot + 4
  let iU : ℕ := if pol then 4 * slot + 4 else 4 * slot + 3
  have hs_lt : slot < (lowerBitReads Φ v).length ∧ ((lowerBitReads Φ v)[slot]'(by
      cases pol <;> simp [kind] at hspec <;> exact hspec.1)).pol = pol := by
    cases pol
    · simp only [kind, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, false_or] at hspec
      refine ⟨hspec.1, ?_⟩
      cases hp : ((lowerBitReads Φ v)[slot]'hspec.1).pol
      · rfl
      · simp [hp] at hspec
    · simp only [kind, ↓reduceIte, reduceCtorEq, false_and, false_or] at hspec
      refine ⟨hspec.1, ?_⟩
      cases hp : ((lowerBitReads Φ v)[slot]'hspec.1).pol
      · simp [hp] at hspec
      · rfl
  have hiV_lt : iV < lowerBitLen Φ v := by cases pol <;> dsimp [iV] <;> omega
  have hiU_lt : iU < lowerBitLen Φ v := by cases pol <;> dsimp [iU] <;> omega
  have htv_eq : bitCore Φ v (lowerPortTargets Φ v kind slot).1 = compBitRing Φ v iV := by
    cases pol <;> rfl
  have htu_eq : bitCore Φ v (lowerPortTargets Φ v kind slot).2 = compBitRing Φ v iU := by
    cases pol <;> rfl
  have htv_node : ((lowerHT Φ).node (compBitRing Φ v iV)).wi = some (.inr (.inl (f .a))) ∧
      ((lowerHT Φ).node (compBitRing Φ v iV)).hi = some (compBitRing Φ v iU) := by
    change (bitHTNode Φ v (.ring (ringFin _ iV))).wi = _ ∧
      (bitHTNode Φ v (.ring (ringFin _ iV))).hi = _
    unfold bitHTNode
    dsimp only [ringFin]
    simp only [Nat.mod_eq_of_lt hiV_lt]
    have hne0 : iV ≠ 0 := by cases pol <;> dsimp [iV] <;> omega
    have hne1 : iV ≠ 1 := by cases pol <;> dsimp [iV] <;> omega
    have h3 : 3 ≤ iV ∧ (iV - 3) / 4 < (lowerBitReads Φ v).length := by
      cases pol <;> dsimp [iV] <;> omega
    have hdiv : (iV - 3) / 4 = slot := by cases pol <;> dsimp [iV] <;> omega
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    have hdiv' : (iV - 3) / 4 = slot := hdiv
    simp only [hdiv', hs_lt.2]
    cases pol
    · have hf' : lowerPortLookup (lowerCompileProg Φ) v .r0 slot = some f := by simpa using hf
      have h1 : 4 * slot + 4 - 1 = 4 * slot + 3 := by omega
      simp [iV, iU, lowerPortCore, hf', h1, compBitRing, bitCore, ringFin]
    · have hf' : lowerPortLookup (lowerCompileProg Φ) v .r1 slot = some f := by simpa using hf
      have h1 : 4 * slot + 5 - 1 = 4 * slot + 4 := by omega
      simp [iV, iU, lowerPortCore, hf', h1, compBitRing, bitCore, ringFin]
  have htu_node : ((lowerHT Φ).node (compBitRing Φ v iU)).si = some (compBitRing Φ v iV) ∧
      ((lowerHT Φ).node (compBitRing Φ v iU)).hi = some (.inr (.inl (f .c))) := by
    change (bitHTNode Φ v (.ring (ringFin _ iU))).si = _ ∧
      (bitHTNode Φ v (.ring (ringFin _ iU))).hi = _
    unfold bitHTNode
    dsimp only [ringFin]
    simp only [Nat.mod_eq_of_lt hiU_lt]
    have hne0 : iU ≠ 0 := by cases pol <;> dsimp [iU] <;> omega
    have hne1 : iU ≠ 1 := by cases pol <;> dsimp [iU] <;> omega
    have h3 : 3 ≤ iU ∧ (iU - 3) / 4 < (lowerBitReads Φ v).length := by
      cases pol <;> dsimp [iU] <;> omega
    have hdiv : (iU - 3) / 4 = slot := by cases pol <;> dsimp [iU] <;> omega
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    have hdiv' : (iU - 3) / 4 = slot := hdiv
    simp only [hdiv', hs_lt.2]
    cases pol
    · have hf' : lowerPortLookup (lowerCompileProg Φ) v .r0 slot = some f := by simpa using hf
      simp [iV, iU, lowerPortCore, hf', compBitRing, bitCore, ringFin]
    · have hf' : lowerPortLookup (lowerCompileProg Φ) v .r1 slot = some f := by simpa using hf
      simp [iV, iU, lowerPortCore, hf', compBitRing, bitCore, ringFin]
  have hbp_pair : bitPartner hL6 hLeven pol (.ring (ringFin (by omega) iV)) =
      .ring (ringFin (by omega) iU) := by
    unfold bitPartner bitRingPartner
    cases pol
    · have hiV' : (4 * slot + 4) % lowerBitLen Φ v = 4 * slot + 4 := by
        simpa [iV] using Nat.mod_eq_of_lt hiV_lt
      have hiU' : (4 * slot + 3) % lowerBitLen Φ v = 4 * slot + 3 := by
        simpa [iU] using Nat.mod_eq_of_lt hiU_lt
      have hlast : 4 * slot + 4 ≠ lowerBitLen Φ v - 1 := by omega
      have hodd : (4 * slot + 4) % 2 ≠ 1 := by omega
      simp [iV, iU, ringFin, hiV', hiU', hlast, hodd]
    · have hiV' : (4 * slot + 5) % lowerBitLen Φ v = 4 * slot + 5 := by
        simpa [iV] using Nat.mod_eq_of_lt hiV_lt
      have hiU' : (4 * slot + 4) % lowerBitLen Φ v = 4 * slot + 4 := by
        simpa [iU] using Nat.mod_eq_of_lt hiU_lt
      have h1 : 4 * slot + 5 ≠ 1 := by omega
      have hev : (4 * slot + 5) % 2 ≠ 0 := by omega
      simp [iV, iU, ringFin, hiV', hiU', h1, hev]
  have hinitR : ∀ (μ : Matching (LowerCoreV Φ)),
      (∀ x, (∃ r, .inr (.inl (f r)) = x) →
        μ.val x = if h : ∃ r, .inr (.inl (f r)) = x then .inr (.inl (f (raw4Partner h.choose))) else x) →
      ∀ r : Raw4V, μ.val (.inr (.inl (f r))) = .inr (.inl (f (raw4Partner r))) := by
    intro μ hμ r
    have h1 := hμ (.inr (.inl (f r))) ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    rw [dif_pos hex] at h1
    rwa [hEmbInj hex.choose_spec] at h1
  intro μ hacc hcE hμR hBits
  have hR := hinitR μ hμR
  -- Forward step 1: (cE, ent)
  have hent_si : ((lowerHT Φ).node (.inr (.inl (f .ent)))).si = some cE := by
    rw [hRawNode .ent]; rfl
  have hent_out : μ.val (.inr (.inl (f .ent))) ∈ ((lowerHT Φ).node (.inr (.inl (f .ent)))).outs := by
    rw [hR .ent, hRawNode .ent]; simp [raw4HTNode, raw4Partner, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc hcE hent_si hent_out with
    ⟨μ1, hs1, h1cE, h1ent, h1a, h1out⟩
  rw [hR .ent] at h1a h1out
  have hacc1 := ht_accept_step (lowerHT Φ) hs1
  -- Forward step 2: (a, compBitRing iV) via wi
  have h1_iV : μ1.val (compBitRing Φ v iV) = compBitRing Φ v iU := by
    rw [h1out (compBitRing Φ v iV) (fun h => hNotBitE (h ▸ trivial)) (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) iV))
    rw [hval, hbp_pair] at this
    exact this
  rcases ht_step_wi (lowerHT Φ) hacc1 h1a htv_node.1 (by rw [h1_iV]; exact htv_node.2) with
    ⟨μ2, hs2, h2a, h2iV, h2iU, h2out⟩
  rw [h1_iV] at h2iU h2out
  have hacc2 := ht_accept_step (lowerHT Φ) hs2
  -- Forward step 3: (compBitRing iU, c) via si
  have h2c : μ2.val (.inr (.inl (f .c))) = .inr (.inl (f .out)) := by
    rw [h2out _ (fun h => by cases hEmbInj h) (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]),
        h1out _ (hDisjE .c) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
    exact hR .c
  have hc_si : ((lowerHT Φ).node (.inr (.inl (f .c)))).si = some (compBitRing Φ v iU) := by
    rw [hRawNode .c, htu_eq]; rfl
  have hc_out : μ2.val (.inr (.inl (f .c))) ∈ ((lowerHT Φ).node (.inr (.inl (f .c)))).outs := by
    rw [h2c, hRawNode .c]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc2 h2iU hc_si hc_out with
    ⟨μ3, hs3, h3iU, h3c, h3out_v, h3out⟩
  rw [h2c] at h3out_v h3out
  have hacc3 := ht_accept_step (lowerHT Φ) hs3
  have h3_cE : μ3.val cE = .inr (.inl (f .ent)) := by
    rw [h3out cE (fun h => hNotBitE (h ▸ trivial)) (hDisjE .c).symm (hDisjE .out).symm,
        h2out cE (hDisjE .a).symm (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h1cE]
  have h3_ent : μ3.val (.inr (.inl (f .ent))) = cE := by
    rw [h3out _ (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h2out _ (fun h => by cases hEmbInj h) (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]),
        h1ent]
  have h3_a : μ3.val (.inr (.inl (f .a))) = compBitRing Φ v iV := by
    rw [h3out _ (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]; exact h2a
  have h3_outside : ∀ z, ¬ (∃ r, .inr (.inl (f r)) = z) → ¬ isBit Φ z → z ≠ cE → μ3.val z = μ.val z := by
    intro z hzR hzB hzcE
    rw [h3out z (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩),
        h2out z (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h1out z hzcE (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩)]
  refine ⟨μ3, .head hs1 (.head hs2 (.single hs3)), hacc3, h3_cE, h3_ent, h3out_v, h3_outside, ?_⟩
  -- Phase 2: (ent, a) → (iV, iU) → (c, out)
  intro μ4 hacc4 h4ent h4out _h4cO h4R h4Bits
  have h4a : μ4.val (.inr (.inl (f .a))) = compBitRing Φ v iV := by
    rw [h4R _ ⟨.a, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h), h3_a]
  have ha_si : ((lowerHT Φ).node (.inr (.inl (f .a)))).si = some (.inr (.inl (f .ent))) := by
    rw [hRawNode .a]; rfl
  have ha_out : μ4.val (.inr (.inl (f .a))) ∈ ((lowerHT Φ).node (.inr (.inl (f .a)))).outs := by
    rw [h4a, hRawNode .a, htv_eq]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc4 h4ent ha_si ha_out with
    ⟨μ5, hs5, h5ent, h5a, h5iV, h5out⟩
  rw [h4a] at h5iV h5out
  have hacc5 := ht_accept_step (lowerHT Φ) hs5
  -- T4 step 2: (compBitRing iV, compBitRing iU) via si
  have h5_iU : μ5.val (compBitRing Φ v iU) = .inr (.inl (f .c)) := by
    rw [h5out _ (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore])
          (compBitRing_ne_of_lt Φ v hiU_lt hiV_lt (by cases pol <;> dsimp [iV, iU] <;> omega)),
        h4Bits (compBitRing Φ v iU) trivial, h3iU]
  have hiU_out : μ5.val (compBitRing Φ v iU) ∈ ((lowerHT Φ).node (compBitRing Φ v iU)).outs := by
    rw [h5_iU, HTNode.mem_outs_iff]; exact Or.inr htu_node.2
  rcases ht_step_si (lowerHT Φ) hacc5 h5iV htu_node.1 hiU_out with
    ⟨μ6, hs6, h6iV, h6iU, h6c, h6out⟩
  rw [h5_iU] at h6c h6out
  have hacc6 := ht_accept_step (lowerHT Φ) hs6
  -- T4 step 3: (c, out) via si
  have h6_out : μ6.val (.inr (.inl (f .out))) = cO := by
    rw [h6out _ (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h),
        h5out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (by simp [compBitRing, bitCore]),
        h4out]
  have hout_si : ((lowerHT Φ).node (.inr (.inl (f .out)))).si = some (.inr (.inl (f .c))) := by
    rw [hRawNode .out]; rfl
  have hout_out : μ6.val (.inr (.inl (f .out))) ∈ ((lowerHT Φ).node (.inr (.inl (f .out)))).outs := by
    rw [h6_out, hRawNode .out]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc6 h6c hout_si hout_out with
    ⟨μ7, hs7, h7c, h7out_v, h7cO, h7out⟩
  rw [h6_out] at h7cO h7out
  have hacc7 := ht_accept_step (lowerHT Φ) hs7
  refine ⟨μ7, .head hs5 (.head hs6 (.single hs7)), hacc7, h7cO, ?_, ?_, ?_⟩
  · rintro z ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    dsimp only; rw [dif_pos hex, hEmbInj hex.choose_spec]
    cases r with
    | ent =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .ent),
            h6out _ (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h),
            h5ent]; rfl
    | a =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .a),
            h6out _ (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h),
            h5a]; rfl
    | c => exact h7c
    | out => exact h7out_v
    | sr s =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO (.sr s)),
            h6out _ (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h),
            h5out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (by simp [compBitRing, bitCore]),
            h4R _ ⟨.sr s, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h3out _ (by simp [compBitRing, bitCore]) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h2out _ (fun h => by cases hEmbInj h) (by simp [compBitRing, bitCore]) (by simp [compBitRing, bitCore]),
            h1out _ (hDisjE (.sr s)) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
        exact hR (.sr s)
  · intro w b
    change μ7.val (bitCore Φ w b) = _
    by_cases hw : w = v
    · subst hw
      by_cases hV : bitCore Φ w b = compBitRing Φ w iV
      · rw [hV, h7out (compBitRing Φ w iV) (by simp [compBitRing]) (by simp [compBitRing])
              (fun h => hNotBitO (h ▸ trivial)), h6iV]
        have hb : b = .ring (ringFin (by omega) iV) := by
          simp [bitCore, compBitRing] at hV; exact hV
        rw [hb, hval, hbp_pair]; rfl
      · by_cases hU : bitCore Φ w b = compBitRing Φ w iU
        · rw [hU, h7out (compBitRing Φ w iU) (by simp [compBitRing]) (by simp [compBitRing])
                (fun h => hNotBitO (h ▸ trivial)), h6iU]
          have hb : b = .ring (ringFin (by omega) iU) := by
            simp [bitCore, compBitRing] at hU; exact hU
          rw [hb, hval, ← hbp_pair, bitPartner_involutive]; rfl
        · rw [h7out (bitCore Φ w b) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h6out (bitCore Φ w b) hV hU (by simp),
              h5out (bitCore Φ w b) (by simp) (by simp) hV,
              h4Bits (bitCore Φ w b) trivial,
              h3out (bitCore Φ w b) hU (by simp) (by simp),
              h2out (bitCore Φ w b) (by simp) hV hU,
              h1out (bitCore Φ w b) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
          exact hBits w b
    · have hne_w : ∀ b', bitCore Φ w b ≠ bitCore Φ v b' := by
        intro b' h; simp [bitCore] at h; exact hw h.1
      rw [h7out (bitCore Φ w b) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
          h6out (bitCore Φ w b) (hne_w _) (hne_w _) (by simp),
          h5out (bitCore Φ w b) (by simp) (by simp) (hne_w _),
          h4Bits (bitCore Φ w b) trivial,
          h3out (bitCore Φ w b) (hne_w _) (by simp) (by simp),
          h2out (bitCore Φ w b) (by simp) (hne_w _) (hne_w _),
          h1out (bitCore Φ w b) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
      exact hBits w b
  · intro z hzR hzB hzcO
    rw [h7out z (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩) hzcO,
        h6out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩),
        h5out z (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial))]
/-- `TwoPhase` lemma for `Raw4V` on `.f01` (`a v = false ↦ Function.update a v true`). -/
theorem raw4_twoPhase_f01 (Φ : QBF) (v : Fin Φ.qprefix.length)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v .f01 0 = some f)
    (cE cO : LowerCoreV Φ)
    (hRawNode : ∀ r : Raw4V, (lowerHT Φ).node (.inr (.inl (f r))) =
      raw4HTNode (fun r => .inr (.inl (f r))) cE cO
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).1)
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).2) r)
    (hNotBitE : ¬ isBit Φ cE) (hNotBitO : ¬ isBit Φ cO)
    (hDisjE : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cE)
    (hDisjO : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cO)
    (a : Fin Φ.qprefix.length → Bool) (hval : a v = false) :
    TwoPhase Φ (fun z => ∃ r : Raw4V, .inr (.inl (f r)) = z)
      (.inr (.inl (f .ent))) (.inr (.inl (f .out))) cE cO
      (fun z => if h : ∃ r, .inr (.inl (f r)) = z then .inr (.inl (f (raw4Partner h.choose))) else z)
      a (Function.update a v true) := by
  have hEmbInj : Function.Injective (fun r : Raw4V => (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ)) := by
    intro r1 r2 h
    exact lowerPortLookup_injective (lowerCompileProg Φ) v .f01 0 f hf
      (Sum.inl.inj (Sum.inr.inj h))
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hLeven : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  let L := lowerBitLen Φ v
  let m := L / 2 - 1
  have hm_eq : 1 + 2 * m = L - 1 := by omega
  have htv_eq : bitCore Φ v (lowerPortTargets Φ v .f01 0).1 = compBitRing Φ v 0 := rfl
  have htu_eq : bitCore Φ v (lowerPortTargets Φ v .f01 0).2 = bitCore Φ v .l0 := rfl
  have hB0_node : ((lowerHT Φ).node (compBitRing Φ v 0)).si = some (.inr (.inl (f .a))) ∧
      ((lowerHT Φ).node (compBitRing Φ v 0)).lo = some (compBitRing Φ v (L - 1)) := by
    change (bitHTNode Φ v (.ring (ringFin (by omega) 0))).si = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 0))).lo = _
    unfold bitHTNode; simp [lowerPortCore, hf, compBitRing, bitCore, ringFin, L]
  have hL1_node : ((lowerHT Φ).node (bitCore Φ v .l1)).si = some (compBitRing Φ v 1) ∧
      ((lowerHT Φ).node (bitCore Φ v .l1)).lo = some (bitCore Φ v .l0) := by
    change (bitHTNode Φ v .l1).si = _ ∧ (bitHTNode Φ v .l1).lo = _
    unfold bitHTNode; simp [compBitRing, bitCore, ringFin]
  have hL0_node : ((lowerHT Φ).node (bitCore Φ v .l0)).si = some (compBitRing Φ v 0) ∧
      ((lowerHT Φ).node (bitCore Φ v .l0)).lo = some (.inr (.inl (f .c))) := by
    change (bitHTNode Φ v .l0).si = _ ∧ (bitHTNode Φ v .l0).lo = _
    unfold bitHTNode; simp [lowerPortCore, hf, compBitRing, bitCore, ringFin]
  have hinitR : ∀ (μ : Matching (LowerCoreV Φ)),
      (∀ x, (∃ r, .inr (.inl (f r)) = x) →
        μ.val x = if h : ∃ r, .inr (.inl (f r)) = x then .inr (.inl (f (raw4Partner h.choose))) else x) →
      ∀ r : Raw4V, μ.val (.inr (.inl (f r))) = .inr (.inl (f (raw4Partner r))) := by
    intro μ hμ r
    have h1 := hμ (.inr (.inl (f r))) ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    rw [dif_pos hex] at h1
    rwa [hEmbInj hex.choose_spec] at h1
  have hne_ring_l0 : ∀ j, bitCore Φ v .l0 ≠ compBitRing Φ v j := by intro j; simp [bitCore, compBitRing]
  have hne_ring_l1 : ∀ j, bitCore Φ v .l1 ≠ compBitRing Φ v j := by intro j; simp [bitCore, compBitRing]
  have hne_raw_bit : ∀ (r : Raw4V) (b : BitV L), (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ bitCore Φ v b := by
    intro r b; simp [bitCore]
  intro μ hacc hcE hμR hBits
  have hR := hinitR μ hμR
  -- Step 1: (cE, ent)
  have hent_si : ((lowerHT Φ).node (.inr (.inl (f .ent)))).si = some cE := by
    rw [hRawNode .ent]; rfl
  have hent_out : μ.val (.inr (.inl (f .ent))) ∈ ((lowerHT Φ).node (.inr (.inl (f .ent)))).outs := by
    rw [hR .ent, hRawNode .ent]; simp [raw4HTNode, raw4Partner, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc hcE hent_si hent_out with
    ⟨μ1, hs1, h1cE, h1ent, h1a, h1out⟩
  rw [hR .ent] at h1a h1out
  have hacc1 := ht_accept_step (lowerHT Φ) hs1
  -- Step 2: (a, B 0)
  have hB0_part : μ1.val (compBitRing Φ v 0) = compBitRing Φ v (L - 1) := by
    rw [h1out (compBitRing Φ v 0) (fun h => hNotBitE (h ▸ trivial)) (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) 0))
    rw [hval] at this
    simpa [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L, Nat.mod_eq_of_lt (by omega : L - 1 < L)] using this
  have hB0_out : μ1.val (compBitRing Φ v 0) ∈ ((lowerHT Φ).node (compBitRing Φ v 0)).outs := by
    rw [hB0_part, HTNode.mem_outs_iff]; exact Or.inl hB0_node.2
  rcases ht_step_si (lowerHT Φ) hacc1 h1a hB0_node.1 hB0_out with
    ⟨μ2, hs2, h2a, h2B0, h2top, h2out⟩
  rw [hB0_part] at h2top h2out
  have hacc2 := ht_accept_step (lowerHT Φ) hs2
  -- Step 3: bit_ring_walk_down (base = 1, m = L/2 - 1)
  have h2_pairs : ∀ t < m, μ2.val (compBitRing Φ v (1 + 2 * t + 1)) = compBitRing Φ v (1 + 2 * t) := by
    intro t ht
    have hlt1 : 1 + 2 * t + 1 < L := by omega
    have hlt2 : 1 + 2 * t < L := by omega
    rw [h2out (compBitRing Φ v (1 + 2 * t + 1)) (by simp [compBitRing])
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega))
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)),
        h1out (compBitRing Φ v (1 + 2 * t + 1)) (fun h => hNotBitE (h ▸ trivial))
          (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) (1 + 2 * t + 1)))
    rw [hval] at this
    have hmod1 : (1 + 2 * t + 1) % L = 1 + 2 * t + 1 := Nat.mod_eq_of_lt hlt1
    have hmod2 : (1 + 2 * t) % L = 1 + 2 * t := Nat.mod_eq_of_lt hlt2
    have hneL1 : 1 + 2 * t + 1 ≠ L - 1 := by omega
    have hodd : (1 + 2 * t + 1) % 2 ≠ 1 := by omega
    simpa [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L, hmod1, hmod2, hneL1, hodd] using this
  rcases bit_ring_walk_down Φ v 1 (by omega) m (by omega) μ2 hacc2
      (by rwa [hm_eq]) h2_pairs with
    ⟨μ3, hR3, hacc3, h3B1, h3pairs, h3out⟩
  -- Step 4: (B 1, l1)
  have h3_l1 : μ3.val (bitCore Φ v .l1) = bitCore Φ v .l0 := by
    rw [h3out (bitCore Φ v .l1) (fun j _ _ => hne_ring_l1 j),
        h2out (bitCore Φ v .l1) (by simp [bitCore]) (hne_ring_l1 0) (hne_ring_l1 (L - 1)),
        h1out (bitCore Φ v .l1) (fun h => hNotBitE (h ▸ trivial)) (by simp [bitCore]) (by simp [bitCore])]
    have := hBits v .l1
    rw [hval] at this; exact this
  have hL1_out : μ3.val (bitCore Φ v .l1) ∈ ((lowerHT Φ).node (bitCore Φ v .l1)).outs := by
    rw [h3_l1, HTNode.mem_outs_iff]; exact Or.inl hL1_node.2
  rcases ht_step_si (lowerHT Φ) hacc3 h3B1 hL1_node.1 hL1_out with
    ⟨μ4, hs4, h4B1, h4l1, h4l0, h4out⟩
  rw [h3_l1] at h4l0 h4out
  have hacc4 := ht_accept_step (lowerHT Φ) hs4
  -- Step 5: (l0, c)
  have h4_c : μ4.val (.inr (.inl (f .c))) = .inr (.inl (f .out)) := by
    rw [h4out _ (hne_raw_bit .c _) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h3out _ (fun j _ _ => hne_raw_bit .c _),
        h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h1out _ (hDisjE .c) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
    exact hR .c
  have hc_si : ((lowerHT Φ).node (.inr (.inl (f .c)))).si = some (bitCore Φ v .l0) := by
    rw [hRawNode .c, htu_eq]; rfl
  have hc_out : μ4.val (.inr (.inl (f .c))) ∈ ((lowerHT Φ).node (.inr (.inl (f .c)))).outs := by
    rw [h4_c, hRawNode .c]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc4 h4l0 hc_si hc_out with
    ⟨μ5, hs5, h5l0, h5c, h5out_v, h5out⟩
  rw [h4_c] at h5out_v h5out
  have hacc5 := ht_accept_step (lowerHT Φ) hs5
  have h5_outside : ∀ z, ¬ (∃ r, .inr (.inl (f r)) = z) → ¬ isBit Φ z → z ≠ cE → μ5.val z = μ.val z := by
    intro z hzR hzB hzcE
    rw [h5out z (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩),
        h4out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h3out z (fun j _ _ h => hzB (h ▸ trivial)),
        h2out z (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h1out z hzcE (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩)]
  have h5_cE : μ5.val cE = .inr (.inl (f .ent)) := by
    rw [h5out cE (fun h => hNotBitE (h ▸ trivial)) (hDisjE .c).symm (hDisjE .out).symm,
        h4out cE (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h3out cE (fun j _ _ h => hNotBitE (h ▸ trivial)),
        h2out cE (hDisjE .a).symm (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h1cE]
  have h5_ent : μ5.val (.inr (.inl (f .ent))) = cE := by
    rw [h5out _ (hne_raw_bit .ent _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h4out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h3out _ (fun j _ _ => hne_raw_bit .ent _),
        h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h1ent]
  have h5_a : μ5.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h5out _ (hne_raw_bit .a _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h4out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (hne_raw_bit .a _),
        h3out _ (fun j _ _ => hne_raw_bit .a _)]
    exact h2a
  refine ⟨μ5, .head hs1 (.head hs2 (hR3.trans (.head hs4 (.single hs5)))), hacc5,
    h5_cE, h5_ent, h5out_v, h5_outside, ?_⟩
  -- Phase 2: (ent, a) → (B 0, l0) → (c, out)
  intro μ6 hacc6 h6ent h6out _h6cO h6R h6Bits
  have h6_a : μ6.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h6R _ ⟨.a, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h), h5_a]
  have ha_si : ((lowerHT Φ).node (.inr (.inl (f .a)))).si = some (.inr (.inl (f .ent))) := by
    rw [hRawNode .a]; rfl
  have ha_out : μ6.val (.inr (.inl (f .a))) ∈ ((lowerHT Φ).node (.inr (.inl (f .a)))).outs := by
    rw [h6_a, hRawNode .a, htv_eq]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc6 h6ent ha_si ha_out with
    ⟨μ7, hs7, h7ent, h7a, h7B0, h7out⟩
  rw [h6_a] at h7B0 h7out
  have hacc7 := ht_accept_step (lowerHT Φ) hs7
  -- Step 2: (B 0, l0)
  have h7_l0 : μ7.val (bitCore Φ v .l0) = .inr (.inl (f .c)) := by
    rw [h7out (bitCore Φ v .l0) (by simp [bitCore]) (by simp [bitCore]) (hne_ring_l0 0),
        h6Bits (bitCore Φ v .l0) trivial, h5l0]
  have hL0_out : μ7.val (bitCore Φ v .l0) ∈ ((lowerHT Φ).node (bitCore Φ v .l0)).outs := by
    rw [h7_l0, HTNode.mem_outs_iff]; exact Or.inl hL0_node.2
  rcases ht_step_si (lowerHT Φ) hacc7 h7B0 hL0_node.1 hL0_out with
    ⟨μ8, hs8, h8B0, h8l0, h8c, h8out⟩
  rw [h7_l0] at h8c h8out
  have hacc8 := ht_accept_step (lowerHT Φ) hs8
  -- Step 3: (c, out)
  have h8_out : μ8.val (.inr (.inl (f .out))) = cO := by
    rw [h8out _ (hne_raw_bit .out _) (hne_raw_bit .out _) (fun h => by cases hEmbInj h),
        h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit .out _),
        h6out]
  have hout_si : ((lowerHT Φ).node (.inr (.inl (f .out)))).si = some (.inr (.inl (f .c))) := by
    rw [hRawNode .out]; rfl
  have hout_out : μ8.val (.inr (.inl (f .out))) ∈ ((lowerHT Φ).node (.inr (.inl (f .out)))).outs := by
    rw [h8_out, hRawNode .out]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc8 h8c hout_si hout_out with
    ⟨μ9, hs9, h9c, h9out_v, h9cO, h9out⟩
  rw [h8_out] at h9cO h9out
  have hacc9 := ht_accept_step (lowerHT Φ) hs9
  refine ⟨μ9, .head hs7 (.head hs8 (.single hs9)), hacc9, h9cO, ?_, ?_, ?_⟩
  · rintro z ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    dsimp only; rw [dif_pos hex, hEmbInj hex.choose_spec]
    cases r with
    | ent =>
        rw [h9out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .ent),
            h8out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (fun h => by cases hEmbInj h),
            h7ent]; rfl
    | a =>
        rw [h9out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .a),
            h8out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (fun h => by cases hEmbInj h),
            h7a]; rfl
    | c => exact h9c
    | out => exact h9out_v
    | sr s =>
        rw [h9out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO (.sr s)),
            h8out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h),
            h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _),
            h6R _ ⟨.sr s, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h5out _ (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h4out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h3out _ (fun j _ _ => hne_raw_bit (.sr s) _),
            h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h1out _ (hDisjE (.sr s)) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
        exact hR (.sr s)
  · intro w b
    change μ9.val (bitCore Φ w b) = _
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self]
      cases b with
      | l0 =>
          rw [h9out (bitCore Φ w .l0) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)), h8l0]
          rfl
      | l1 =>
          rw [h9out (bitCore Φ w .l1) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h8out (bitCore Φ w .l1) (hne_ring_l1 0) (by simp [bitCore]) (by simp),
              h7out (bitCore Φ w .l1) (by simp) (by simp) (hne_ring_l1 0),
              h6Bits (bitCore Φ w .l1) trivial,
              h5out (bitCore Φ w .l1) (by simp [bitCore]) (by simp) (by simp),
              h4l1]
          rfl
      | sl1 s =>
          have hne_s : ∀ b' : BitV L, b' ≠ .sl1 s → bitCore Φ w (.sl1 s) ≠ bitCore Φ w b' := by
            intro b' hne h; simp [bitCore] at h; exact hne h.symm
          rw [h9out (bitCore Φ w (.sl1 s)) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h8out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (hne_s _ (by simp)) (by simp),
              h7out (bitCore Φ w (.sl1 s)) (by simp) (by simp) (hne_s _ (by simp)),
              h6Bits (bitCore Φ w (.sl1 s)) trivial,
              h5out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (by simp) (by simp),
              h4out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (hne_s _ (by simp)) (hne_s _ (by simp)),
              h3out (bitCore Φ w (.sl1 s)) (fun j _ _ => hne_s _ (by simp)),
              h2out (bitCore Φ w (.sl1 s)) (by simp) (hne_s _ (by simp)) (hne_s _ (by simp)),
              h1out (bitCore Φ w (.sl1 s)) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
          have := hBits w (.sl1 s); rw [hval] at this; exact this
      | ring idx =>
          rcases idx with ⟨i, hi⟩
          have hri : bitCore Φ w (.ring ⟨i, hi⟩) = compBitRing Φ w i := by
            simp [compBitRing, bitCore, ringFin, Nat.mod_eq_of_lt hi]
          rw [hri]
          by_cases h0 : i = 0
          · subst h0
            rw [h9out (compBitRing Φ w 0) (by simp [compBitRing]) (by simp [compBitRing])
                  (fun h => hNotBitO (h ▸ trivial)), h8B0]
            rfl
          · by_cases h1 : i = 1
            · subst h1
              rw [h9out (compBitRing Φ w 1) (by simp [compBitRing]) (by simp [compBitRing])
                    (fun h => hNotBitO (h ▸ trivial)),
                  h8out (compBitRing Φ w 1) (compBitRing_ne_of_lt Φ w (by omega) (by omega) (by omega))
                    (hne_ring_l0 1).symm (by simp [compBitRing]),
                  h7out (compBitRing Φ w 1) (by simp [compBitRing]) (by simp [compBitRing])
                    (compBitRing_ne_of_lt Φ w (by omega) (by omega) (by omega)),
                  h6Bits (compBitRing Φ w 1) trivial,
                  h5out (compBitRing Φ w 1) (hne_ring_l0 1).symm (by simp [compBitRing]) (by simp [compBitRing]),
                  h4B1]
              rfl
            · rw [h9out (compBitRing Φ w i) (by simp [compBitRing]) (by simp [compBitRing])
                    (fun h => hNotBitO (h ▸ trivial)),
                  h8out (compBitRing Φ w i) (compBitRing_ne_of_lt Φ w hi (by omega) h0)
                    (hne_ring_l0 i).symm (by simp [compBitRing]),
                  h7out (compBitRing Φ w i) (by simp [compBitRing]) (by simp [compBitRing])
                    (compBitRing_ne_of_lt Φ w hi (by omega) h0),
                  h6Bits (compBitRing Φ w i) trivial,
                  h5out (compBitRing Φ w i) (hne_ring_l0 i).symm (by simp [compBitRing]) (by simp [compBitRing]),
                  h4out (compBitRing Φ w i) (compBitRing_ne_of_lt Φ w hi (by omega) h1)
                    (hne_ring_l1 i).symm (hne_ring_l0 i).symm]
              by_cases hev : i % 2 = 0
              · have ht : (i - 2) / 2 < m := by omega
                have hi1 : i = 1 + 2 * ((i - 2) / 2) + 1 := by omega
                have hi2 : 1 + 2 * ((i - 2) / 2) + 2 = i + 1 := by omega
                have hp := (h3pairs ((i - 2) / 2) ht).1
                rw [← hi1, hi2] at hp
                rw [hp]
                simp [compBitRing, bitCore, bitPartner, ringFin, h0, h1, hev, Nat.mod_eq_of_lt (by omega : i + 1 < lowerBitLen Φ w)]
              · have ht : (i - 3) / 2 < m := by omega
                have hi1 : i = 1 + 2 * ((i - 3) / 2) + 2 := by omega
                have hi2 : 1 + 2 * ((i - 3) / 2) + 1 = i - 1 := by omega
                have hp := (h3pairs ((i - 3) / 2) ht).2
                rw [← hi1, hi2] at hp
                rw [hp]
                simp [compBitRing, bitCore, bitPartner, ringFin, h0, h1, hev, Nat.mod_eq_of_lt (by omega : i - 1 < lowerBitLen Φ w)]
    · rw [Function.update_of_ne hw]
      have hne_w : ∀ b', bitCore Φ w b ≠ bitCore Φ v b' := by
        intro b' h; simp [bitCore] at h; exact hw h.1
      rw [h9out (bitCore Φ w b) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
          h8out (bitCore Φ w b) (hne_w _) (hne_w _) (by simp),
          h7out (bitCore Φ w b) (by simp) (by simp) (hne_w _),
          h6Bits (bitCore Φ w b) trivial,
          h5out (bitCore Φ w b) (hne_w _) (by simp) (by simp),
          h4out (bitCore Φ w b) (hne_w _) (hne_w _) (hne_w _),
          h3out (bitCore Φ w b) (fun j _ _ => hne_w _),
          h2out (bitCore Φ w b) (by simp) (hne_w _) (hne_w _),
          h1out (bitCore Φ w b) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
      exact hBits w b
  · intro z hzR hzB hzcO
    rw [h9out z (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩) hzcO,
        h8out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩),
        h7out z (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial))]
/-- `TwoPhase` lemma for `Raw4V` on `.f10` (`a v = true ↦ Function.update a v false`). -/
theorem raw4_twoPhase_f10 (Φ : QBF) (v : Fin Φ.qprefix.length)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v .f10 0 = some f)
    (cE cO : LowerCoreV Φ)
    (hRawNode : ∀ r : Raw4V, (lowerHT Φ).node (.inr (.inl (f r))) =
      raw4HTNode (fun r => .inr (.inl (f r))) cE cO
        (bitCore Φ v (lowerPortTargets Φ v .f10 0).1)
        (bitCore Φ v (lowerPortTargets Φ v .f10 0).2) r)
    (hNotBitE : ¬ isBit Φ cE) (hNotBitO : ¬ isBit Φ cO)
    (hDisjE : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cE)
    (hDisjO : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cO)
    (a : Fin Φ.qprefix.length → Bool) (hval : a v = true) :
    TwoPhase Φ (fun z => ∃ r : Raw4V, .inr (.inl (f r)) = z)
      (.inr (.inl (f .ent))) (.inr (.inl (f .out))) cE cO
      (fun z => if h : ∃ r, .inr (.inl (f r)) = z then .inr (.inl (f (raw4Partner h.choose))) else z)
      a (Function.update a v false) := by
  have hEmbInj : Function.Injective (fun r : Raw4V => (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ)) := by
    intro r1 r2 h
    exact lowerPortLookup_injective (lowerCompileProg Φ) v .f10 0 f hf
      (Sum.inl.inj (Sum.inr.inj h))
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hLeven : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  let L := lowerBitLen Φ v
  let m := L / 2 - 1
  have hm_eq : 2 + 2 * m = L := by omega
  have htv_eq : bitCore Φ v (lowerPortTargets Φ v .f10 0).1 = compBitRing Φ v 0 := rfl
  have htu_eq : bitCore Φ v (lowerPortTargets Φ v .f10 0).2 = compBitRing Φ v 1 := rfl
  have hB0_node : ((lowerHT Φ).node (compBitRing Φ v 0)).wi = some (.inr (.inl (f .a))) ∧
      ((lowerHT Φ).node (compBitRing Φ v 0)).hi = some (bitCore Φ v .l0) := by
    change (bitHTNode Φ v (.ring (ringFin (by omega) 0))).wi = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 0))).hi = _
    unfold bitHTNode; simp [lowerPortCore, hf, bitCore, ringFin]
  have hB1_node : ((lowerHT Φ).node (compBitRing Φ v 1)).wi = some (bitCore Φ v .l0) ∧
      ((lowerHT Φ).node (compBitRing Φ v 1)).hi = some (bitCore Φ v .l1) ∧
      ((lowerHT Φ).node (compBitRing Φ v 1)).si = some (compBitRing Φ v 2) ∧
      ((lowerHT Φ).node (compBitRing Φ v 1)).lo = some (.inr (.inl (f .c))) := by
    change (bitHTNode Φ v (.ring (ringFin (by omega) 1))).wi = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 1))).hi = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 1))).si = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 1))).lo = _
    unfold bitHTNode
    have h1mod : 1 % lowerBitLen Φ v = 1 := Nat.mod_eq_of_lt (by omega)
    simp [lowerPortCore, hf, compBitRing, bitCore, ringFin, h1mod]
  have hL0_node : ((lowerHT Φ).node (bitCore Φ v .l0)).wi = some (bitCore Φ v .l1) ∧
      ((lowerHT Φ).node (bitCore Φ v .l0)).hi = some (compBitRing Φ v 1) := by
    change (bitHTNode Φ v .l0).wi = _ ∧ (bitHTNode Φ v .l0).hi = _
    unfold bitHTNode; simp [compBitRing, bitCore, ringFin]
  have hinitR : ∀ (μ : Matching (LowerCoreV Φ)),
      (∀ x, (∃ r, .inr (.inl (f r)) = x) →
        μ.val x = if h : ∃ r, .inr (.inl (f r)) = x then .inr (.inl (f (raw4Partner h.choose))) else x) →
      ∀ r : Raw4V, μ.val (.inr (.inl (f r))) = .inr (.inl (f (raw4Partner r))) := by
    intro μ hμ r
    have h1 := hμ (.inr (.inl (f r))) ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    rw [dif_pos hex] at h1
    rwa [hEmbInj hex.choose_spec] at h1
  have hne_ring_l0 : ∀ j, bitCore Φ v .l0 ≠ compBitRing Φ v j := by intro j; simp [bitCore, compBitRing]
  have hne_ring_l1 : ∀ j, bitCore Φ v .l1 ≠ compBitRing Φ v j := by intro j; simp [bitCore, compBitRing]
  have hne_l0_l1 : bitCore Φ v .l0 ≠ bitCore Φ v .l1 := by simp [bitCore]
  have hne_raw_bit : ∀ (r : Raw4V) (b : BitV L), (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ bitCore Φ v b := by
    intro r b; simp [bitCore]
  have hne_B1_walk : ∀ j, 2 ≤ j → j ≤ 2 + 2 * m → compBitRing Φ v 1 ≠ compBitRing Φ v j := by
    intro j hj1 hj2
    by_cases hjL : j = L
    · rw [hjL, compBitRing_eq_of_mod Φ v (by simp [L] : L % L = 0 % L)]
      exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
    · exact compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)
  intro μ hacc hcE hμR hBits
  have hR := hinitR μ hμR
  -- Step 1: (cE, ent)
  have hent_si : ((lowerHT Φ).node (.inr (.inl (f .ent)))).si = some cE := by
    rw [hRawNode .ent]; rfl
  have hent_out : μ.val (.inr (.inl (f .ent))) ∈ ((lowerHT Φ).node (.inr (.inl (f .ent)))).outs := by
    rw [hR .ent, hRawNode .ent]; simp [raw4HTNode, raw4Partner, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc hcE hent_si hent_out with
    ⟨μ1, hs1, h1cE, h1ent, h1a, h1out⟩
  rw [hR .ent] at h1a h1out
  have hacc1 := ht_accept_step (lowerHT Φ) hs1
  -- Step 2: (a, B 0) via wi (B 0 matched to l0)
  have h1_B0 : μ1.val (compBitRing Φ v 0) = bitCore Φ v .l0 := by
    rw [h1out (compBitRing Φ v 0) (fun h => hNotBitE (h ▸ trivial)) (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) 0))
    rw [hval] at this; simpa [compBitRing, bitCore, bitPartner, ringFin] using this
  rcases ht_step_wi (lowerHT Φ) hacc1 h1a hB0_node.1 (by rw [h1_B0]; exact hB0_node.2) with
    ⟨μ2, hs2, h2a, h2B0, h2l0, h2out⟩
  rw [h1_B0] at h2l0 h2out
  have hacc2 := ht_accept_step (lowerHT Φ) hs2
  -- Step 3: (l0, B 1) via wi (B 1 matched to l1)
  have h2_B1 : μ2.val (compBitRing Φ v 1) = bitCore Φ v .l1 := by
    rw [h2out (compBitRing Φ v 1) (by simp [compBitRing])
          (compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)) (hne_ring_l0 1).symm,
        h1out (compBitRing Φ v 1) (fun h => hNotBitE (h ▸ trivial)) (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) 1))
    rw [hval] at this
    have h1mod : 1 % lowerBitLen Φ v = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [compBitRing, bitCore, bitPartner, ringFin, h1mod] using this
  rcases ht_step_wi (lowerHT Φ) hacc2 h2l0 hB1_node.1 (by rw [h2_B1]; exact hB1_node.2.1) with
    ⟨μ3, hs3, h3l0, h3B1, h3l1, h3out⟩
  rw [h2_B1] at h3l1 h3out
  have hacc3 := ht_accept_step (lowerHT Φ) hs3
  -- Step 4: (l1, l0) via wi (l0 matched to B 1)
  rcases ht_step_wi (lowerHT Φ) hacc3 h3l1 hL0_node.1 (by rw [h3l0]; exact hL0_node.2) with
    ⟨μ4, hs4, h4l1, h4l0, h4B1, h4out⟩
  rw [h3l0] at h4B1 h4out
  have hacc4 := ht_accept_step (lowerHT Φ) hs4
  -- Step 5: (B 1, c) via si
  have h4_c : μ4.val (.inr (.inl (f .c))) = .inr (.inl (f .out)) := by
    rw [h4out _ (hne_raw_bit .c _) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h3out _ (hne_raw_bit .c _) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h1out _ (hDisjE .c) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
    exact hR .c
  have hc_si : ((lowerHT Φ).node (.inr (.inl (f .c)))).si = some (compBitRing Φ v 1) := by
    rw [hRawNode .c, htu_eq]; rfl
  have hc_out : μ4.val (.inr (.inl (f .c))) ∈ ((lowerHT Φ).node (.inr (.inl (f .c)))).outs := by
    rw [h4_c, hRawNode .c]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc4 h4B1 hc_si hc_out with
    ⟨μ5, hs5, h5B1, h5c, h5out_v, h5out⟩
  rw [h4_c] at h5out_v h5out
  have hacc5 := ht_accept_step (lowerHT Φ) hs5
  have h5_outside : ∀ z, ¬ (∃ r, .inr (.inl (f r)) = z) → ¬ isBit Φ z → z ≠ cE → μ5.val z = μ.val z := by
    intro z hzR hzB hzcE
    rw [h5out z (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩),
        h4out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h3out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h2out z (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h1out z hzcE (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩)]
  have h5_cE : μ5.val cE = .inr (.inl (f .ent)) := by
    rw [h5out cE (fun h => hNotBitE (h ▸ trivial)) (hDisjE .c).symm (hDisjE .out).symm,
        h4out cE (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h3out cE (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h2out cE (hDisjE .a).symm (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h1cE]
  have h5_ent : μ5.val (.inr (.inl (f .ent))) = cE := by
    rw [h5out _ (hne_raw_bit .ent _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h4out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h3out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h1ent]
  have h5_a : μ5.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h5out _ (hne_raw_bit .a _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h4out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (hne_raw_bit .a _),
        h3out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (hne_raw_bit .a _)]
    exact h2a
  refine ⟨μ5, .head hs1 (.head hs2 (.head hs3 (.head hs4 (.single hs5)))), hacc5,
    h5_cE, h5_ent, h5out_v, h5_outside, ?_⟩
  -- Phase 2: (ent, a) → bit_ring_walk_down (base=2, m=L/2-1) → (B 2, B 1) → (c, out)
  intro μ6 hacc6 h6ent h6out _h6cO h6R h6Bits
  have h6_a : μ6.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h6R _ ⟨.a, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h), h5_a]
  have ha_si : ((lowerHT Φ).node (.inr (.inl (f .a)))).si = some (.inr (.inl (f .ent))) := by
    rw [hRawNode .a]; rfl
  have ha_out : μ6.val (.inr (.inl (f .a))) ∈ ((lowerHT Φ).node (.inr (.inl (f .a)))).outs := by
    rw [h6_a, hRawNode .a, htv_eq]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc6 h6ent ha_si ha_out with
    ⟨μ7, hs7, h7ent, h7a, h7B0, h7out⟩
  rw [h6_a] at h7B0 h7out
  have hacc7 := ht_accept_step (lowerHT Φ) hs7
  -- Step 2: bit_ring_walk_down (base = 2, m = L/2 - 1)
  have h7_top : μ7.val (compBitRing Φ v (2 + 2 * m)) = compBitRing Φ v (2 + 2 * m) := by
    rw [hm_eq, compBitRing_eq_of_mod Φ v (by simp [L] : L % L = 0 % L)]
    exact h7B0
  have h7_pairs : ∀ t < m, μ7.val (compBitRing Φ v (2 + 2 * t + 1)) = compBitRing Φ v (2 + 2 * t) := by
    intro t ht
    have hlt1 : 2 + 2 * t + 1 < L := by omega
    have hlt2 : 2 + 2 * t < L := by omega
    rw [h7out (compBitRing Φ v (2 + 2 * t + 1)) (by simp [compBitRing]) (by simp [compBitRing])
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)),
        h6Bits (compBitRing Φ v (2 + 2 * t + 1)) trivial,
        h5out (compBitRing Φ v (2 + 2 * t + 1))
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)) (by simp [compBitRing]) (by simp [compBitRing]),
        h4out (compBitRing Φ v (2 + 2 * t + 1)) (hne_ring_l1 _).symm (hne_ring_l0 _).symm
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)),
        h3out (compBitRing Φ v (2 + 2 * t + 1)) (hne_ring_l0 _).symm
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)) (hne_ring_l1 _).symm,
        h2out (compBitRing Φ v (2 + 2 * t + 1)) (by simp [compBitRing])
          (compBitRing_ne_of_lt Φ v hlt1 (by omega) (by omega)) (hne_ring_l0 _).symm,
        h1out (compBitRing Φ v (2 + 2 * t + 1)) (fun h => hNotBitE (h ▸ trivial))
          (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) (2 + 2 * t + 1)))
    rw [hval] at this
    have hmod1 : (2 + 2 * t + 1) % L = 2 + 2 * t + 1 := Nat.mod_eq_of_lt hlt1
    have hmod2 : (2 + 2 * t) % L = 2 + 2 * t := Nat.mod_eq_of_lt hlt2
    have hne0 : 2 + 2 * t + 1 ≠ 0 := by omega
    have hne1 : 2 + 2 * t + 1 ≠ 1 := by omega
    have hev : (2 + 2 * t + 1) % 2 ≠ 0 := by omega
    simpa [compBitRing, bitCore, bitPartner, ringFin, L, hmod1, hmod2, hne0, hne1, hev] using this
  rcases bit_ring_walk_down Φ v 2 (by omega) m (by omega) μ7 hacc7 h7_top h7_pairs with
    ⟨μ8, hR8, hacc8, h8B2, h8pairs, h8out⟩
  -- Step 3: (B 2, B 1) via si
  have h8_B1 : μ8.val (compBitRing Φ v 1) = .inr (.inl (f .c)) := by
    rw [h8out (compBitRing Φ v 1) hne_B1_walk,
        h7out (compBitRing Φ v 1) (by simp [compBitRing]) (by simp [compBitRing])
          (compBitRing_ne_of_lt Φ v (by omega) (by omega) (by omega)),
        h6Bits (compBitRing Φ v 1) trivial, h5B1]
  have hB1_out : μ8.val (compBitRing Φ v 1) ∈ ((lowerHT Φ).node (compBitRing Φ v 1)).outs := by
    rw [h8_B1, HTNode.mem_outs_iff]; exact Or.inl hB1_node.2.2.2
  rcases ht_step_si (lowerHT Φ) hacc8 h8B2 hB1_node.2.2.1 hB1_out with
    ⟨μ9, hs9, h9B2, h9B1, h9c, h9out⟩
  rw [h8_B1] at h9c h9out
  have hacc9 := ht_accept_step (lowerHT Φ) hs9
  -- Step 4: (c, out) via si
  have h9_out : μ9.val (.inr (.inl (f .out))) = cO := by
    rw [h9out _ (hne_raw_bit .out _) (hne_raw_bit .out _) (fun h => by cases hEmbInj h),
        h8out _ (fun j _ _ => hne_raw_bit .out _),
        h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit .out _),
        h6out]
  have hout_si : ((lowerHT Φ).node (.inr (.inl (f .out)))).si = some (.inr (.inl (f .c))) := by
    rw [hRawNode .out]; rfl
  have hout_out : μ9.val (.inr (.inl (f .out))) ∈ ((lowerHT Φ).node (.inr (.inl (f .out)))).outs := by
    rw [h9_out, hRawNode .out]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc9 h9c hout_si hout_out with
    ⟨μ10, hs10, h10c, h10out_v, h10cO, h10out⟩
  rw [h9_out] at h10cO h10out
  have hacc10 := ht_accept_step (lowerHT Φ) hs10
  refine ⟨μ10, .head hs7 (hR8.trans (.head hs9 (.single hs10))), hacc10, h10cO, ?_, ?_, ?_⟩
  · rintro z ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    dsimp only; rw [dif_pos hex, hEmbInj hex.choose_spec]
    cases r with
    | ent =>
        rw [h10out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .ent),
            h9out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (fun h => by cases hEmbInj h),
            h8out _ (fun j _ _ => hne_raw_bit .ent _), h7ent]; rfl
    | a =>
        rw [h10out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .a),
            h9out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (fun h => by cases hEmbInj h),
            h8out _ (fun j _ _ => hne_raw_bit .a _), h7a]; rfl
    | c => exact h10c
    | out => exact h10out_v
    | sr s =>
        rw [h10out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO (.sr s)),
            h9out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h),
            h8out _ (fun j _ _ => hne_raw_bit (.sr s) _),
            h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _),
            h6R _ ⟨.sr s, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h5out _ (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h4out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h3out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h1out _ (hDisjE (.sr s)) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
        exact hR (.sr s)
  · intro w b
    change μ10.val (bitCore Φ w b) = _
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self]
      cases b with
      | l0 =>
          rw [h10out (bitCore Φ w .l0) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h9out (bitCore Φ w .l0) (hne_ring_l0 2) (hne_ring_l0 1) (by simp),
              h8out (bitCore Φ w .l0) (fun j _ _ => hne_ring_l0 j),
              h7out (bitCore Φ w .l0) (by simp) (by simp) (hne_ring_l0 0),
              h6Bits (bitCore Φ w .l0) trivial,
              h5out (bitCore Φ w .l0) (hne_ring_l0 1) (by simp) (by simp), h4l0]
          rfl
      | l1 =>
          rw [h10out (bitCore Φ w .l1) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h9out (bitCore Φ w .l1) (hne_ring_l1 2) (hne_ring_l1 1) (by simp),
              h8out (bitCore Φ w .l1) (fun j _ _ => hne_ring_l1 j),
              h7out (bitCore Φ w .l1) (by simp) (by simp) (hne_ring_l1 0),
              h6Bits (bitCore Φ w .l1) trivial,
              h5out (bitCore Φ w .l1) (hne_ring_l1 1) (by simp) (by simp), h4l1]
          rfl
      | sl1 s =>
          have hne_s : ∀ b' : BitV L, b' ≠ .sl1 s → bitCore Φ w (.sl1 s) ≠ bitCore Φ w b' := by
            intro b' hne h; simp [bitCore] at h; exact hne h.symm
          rw [h10out (bitCore Φ w (.sl1 s)) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
              h9out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (hne_s _ (by simp)) (by simp),
              h8out (bitCore Φ w (.sl1 s)) (fun j _ _ => hne_s _ (by simp)),
              h7out (bitCore Φ w (.sl1 s)) (by simp) (by simp) (hne_s _ (by simp)),
              h6Bits (bitCore Φ w (.sl1 s)) trivial,
              h5out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (by simp) (by simp),
              h4out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (hne_s _ (by simp)) (hne_s _ (by simp)),
              h3out (bitCore Φ w (.sl1 s)) (hne_s _ (by simp)) (hne_s _ (by simp)) (hne_s _ (by simp)),
              h2out (bitCore Φ w (.sl1 s)) (by simp) (hne_s _ (by simp)) (hne_s _ (by simp)),
              h1out (bitCore Φ w (.sl1 s)) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
          have := hBits w (.sl1 s); rw [hval] at this; exact this
      | ring idx =>
          rcases idx with ⟨i, hi⟩
          have hri : bitCore Φ w (.ring ⟨i, hi⟩) = compBitRing Φ w i := by
            simp [compBitRing, bitCore, ringFin, Nat.mod_eq_of_lt hi]
          rw [hri]
          by_cases h1 : i = 1
          · subst h1
            rw [h10out (compBitRing Φ w 1) (by simp [compBitRing]) (by simp [compBitRing])
                  (fun h => hNotBitO (h ▸ trivial)), h9B1]
            simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin,
              Nat.mod_eq_of_lt (by omega : 2 < lowerBitLen Φ w)]
            omega
          · by_cases h2 : i = 2
            · subst h2
              rw [h10out (compBitRing Φ w 2) (by simp [compBitRing]) (by simp [compBitRing])
                    (fun h => hNotBitO (h ▸ trivial)), h9B2]
              simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin,
                Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ w)]
              omega
            · rw [h10out (compBitRing Φ w i) (by simp [compBitRing]) (by simp [compBitRing])
                    (fun h => hNotBitO (h ▸ trivial)),
                  h9out (compBitRing Φ w i) (compBitRing_ne_of_lt Φ w hi (by omega) h2)
                    (compBitRing_ne_of_lt Φ w hi (by omega) h1) (by simp [compBitRing])]
              by_cases h0 : i = 0
              · subst h0
                have ht : m - 1 < m := by omega
                have htop : 2 + 2 * (m - 1) + 2 = L := by omega
                have hprev : 2 + 2 * (m - 1) + 1 = L - 1 := by omega
                have hp := (h8pairs (m - 1) ht).2
                rw [htop, hprev, compBitRing_eq_of_mod Φ w (by simp [L] : L % L = 0 % L)] at hp
                rw [hp]
                simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L,
                  Nat.mod_eq_of_lt (by omega : L - 1 < L)]
              · by_cases hlast : i = L - 1
                · subst hlast
                  have ht : m - 1 < m := by omega
                  have htop : 2 + 2 * (m - 1) + 2 = L := by omega
                  have hprev : 2 + 2 * (m - 1) + 1 = L - 1 := by omega
                  have hp := (h8pairs (m - 1) ht).1
                  rw [htop, hprev, compBitRing_eq_of_mod Φ w (by simp [L] : L % L = 0 % L)] at hp
                  rw [hp]
                  simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L,
                    (by omega : L - 1 ≠ 0)]
                · by_cases hodd : i % 2 = 1
                  · have ht : (i - 3) / 2 < m := by omega
                    have hi1 : i = 2 + 2 * ((i - 3) / 2) + 1 := by omega
                    have hi2 : 2 + 2 * ((i - 3) / 2) + 2 = i + 1 := by omega
                    have hp := (h8pairs ((i - 3) / 2) ht).1
                    rw [← hi1, hi2] at hp
                    rw [hp]
                    simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L, h0, hlast, hodd,
                      Nat.mod_eq_of_lt (by omega : i + 1 < lowerBitLen Φ w)]
                  · have ht : (i - 4) / 2 < m := by omega
                    have hi1 : i = 2 + 2 * ((i - 4) / 2) + 2 := by omega
                    have hi2 : 2 + 2 * ((i - 4) / 2) + 1 = i - 1 := by omega
                    have hp := (h8pairs ((i - 4) / 2) ht).2
                    rw [← hi1, hi2] at hp
                    rw [hp]
                    simp [compBitRing, bitCore, bitPartner, bitRingPartner, ringFin, L, h0, hlast, hodd,
                      Nat.mod_eq_of_lt (by omega : i - 1 < lowerBitLen Φ w)]
    · rw [Function.update_of_ne hw]
      have hne_w : ∀ b', bitCore Φ w b ≠ bitCore Φ v b' := by
        intro b' h; simp [bitCore] at h; exact hw h.1
      rw [h10out (bitCore Φ w b) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
          h9out (bitCore Φ w b) (hne_w _) (hne_w _) (by simp),
          h8out (bitCore Φ w b) (fun j _ _ => hne_w _),
          h7out (bitCore Φ w b) (by simp) (by simp) (hne_w _),
          h6Bits (bitCore Φ w b) trivial,
          h5out (bitCore Φ w b) (hne_w _) (by simp) (by simp),
          h4out (bitCore Φ w b) (hne_w _) (hne_w _) (hne_w _),
          h3out (bitCore Φ w b) (hne_w _) (hne_w _) (hne_w _),
          h2out (bitCore Φ w b) (by simp) (hne_w _) (hne_w _),
          h1out (bitCore Φ w b) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
      exact hBits w b
  · intro z hzR hzB hzcO
    rw [h10out z (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩) hzcO,
        h9out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩),
        h8out z (fun j _ _ h => hzB (h ▸ trivial)),
        h7out z (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial))]
/-- `TwoPhase` lemma for `Raw4V` on `.f01` when `a v = true` (already `1`, stays `1`). -/
theorem raw4_twoPhase_f01_true (Φ : QBF) (v : Fin Φ.qprefix.length)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v .f01 0 = some f)
    (cE cO : LowerCoreV Φ)
    (hRawNode : ∀ r : Raw4V, (lowerHT Φ).node (.inr (.inl (f r))) =
      raw4HTNode (fun r => .inr (.inl (f r))) cE cO
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).1)
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).2) r)
    (hNotBitE : ¬ isBit Φ cE) (hNotBitO : ¬ isBit Φ cO)
    (hDisjE : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cE)
    (hDisjO : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cO)
    (a : Fin Φ.qprefix.length → Bool) (hval : a v = true) :
    TwoPhase Φ (fun z => ∃ r : Raw4V, .inr (.inl (f r)) = z)
      (.inr (.inl (f .ent))) (.inr (.inl (f .out))) cE cO
      (fun z => if h : ∃ r, .inr (.inl (f r)) = z then .inr (.inl (f (raw4Partner h.choose))) else z)
      a (Function.update a v true) := by
  have hEmbInj : Function.Injective (fun r : Raw4V => (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ)) := by
    intro r1 r2 h
    exact lowerPortLookup_injective (lowerCompileProg Φ) v .f01 0 f hf
      (Sum.inl.inj (Sum.inr.inj h))
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have htv_eq : bitCore Φ v (lowerPortTargets Φ v .f01 0).1 = compBitRing Φ v 0 := rfl
  have htu_eq : bitCore Φ v (lowerPortTargets Φ v .f01 0).2 = bitCore Φ v .l0 := rfl
  have hB0_node : ((lowerHT Φ).node (compBitRing Φ v 0)).si = some (.inr (.inl (f .a))) ∧
      ((lowerHT Φ).node (compBitRing Φ v 0)).hi = some (bitCore Φ v .l0) := by
    change (bitHTNode Φ v (.ring (ringFin (by omega) 0))).si = _ ∧
      (bitHTNode Φ v (.ring (ringFin (by omega) 0))).hi = _
    unfold bitHTNode; simp [lowerPortCore, hf, bitCore, ringFin]
  have hL0_node : ((lowerHT Φ).node (bitCore Φ v .l0)).si = some (compBitRing Φ v 0) ∧
      ((lowerHT Φ).node (bitCore Φ v .l0)).lo = some (.inr (.inl (f .c))) := by
    change (bitHTNode Φ v .l0).si = _ ∧ (bitHTNode Φ v .l0).lo = _
    unfold bitHTNode; simp [lowerPortCore, hf, compBitRing, bitCore, ringFin]
  have hinitR : ∀ (μ : Matching (LowerCoreV Φ)),
      (∀ x, (∃ r, .inr (.inl (f r)) = x) →
        μ.val x = if h : ∃ r, .inr (.inl (f r)) = x then .inr (.inl (f (raw4Partner h.choose))) else x) →
      ∀ r : Raw4V, μ.val (.inr (.inl (f r))) = .inr (.inl (f (raw4Partner r))) := by
    intro μ hμ r
    have h1 := hμ (.inr (.inl (f r))) ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    rw [dif_pos hex] at h1
    rwa [hEmbInj hex.choose_spec] at h1
  have hne_ring_l0 : bitCore Φ v .l0 ≠ compBitRing Φ v 0 := by simp [bitCore, compBitRing]
  have hne_raw_bit : ∀ (r : Raw4V) (b : BitV (lowerBitLen Φ v)),
      (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ bitCore Φ v b := by
    intro r b; simp [bitCore]
  intro μ hacc hcE hμR hBits
  have hR := hinitR μ hμR
  -- Phase 1: (cE, ent) → (a, B 0) → (l0, c)
  have hent_si : ((lowerHT Φ).node (.inr (.inl (f .ent)))).si = some cE := by
    rw [hRawNode .ent]; rfl
  have hent_out : μ.val (.inr (.inl (f .ent))) ∈ ((lowerHT Φ).node (.inr (.inl (f .ent)))).outs := by
    rw [hR .ent, hRawNode .ent]; simp [raw4HTNode, raw4Partner, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc hcE hent_si hent_out with
    ⟨μ1, hs1, h1cE, h1ent, h1a, h1out⟩
  rw [hR .ent] at h1a h1out
  have hacc1 := ht_accept_step (lowerHT Φ) hs1
  have h1_B0 : μ1.val (compBitRing Φ v 0) = bitCore Φ v .l0 := by
    rw [h1out (compBitRing Φ v 0) (fun h => hNotBitE (h ▸ trivial)) (by simp [compBitRing]) (by simp [compBitRing])]
    have := hBits v (.ring (ringFin (by omega) 0))
    rw [hval] at this; simpa [compBitRing, bitCore, bitPartner, ringFin] using this
  have hB0_out : μ1.val (compBitRing Φ v 0) ∈ ((lowerHT Φ).node (compBitRing Φ v 0)).outs := by
    rw [h1_B0, HTNode.mem_outs_iff]; exact Or.inr hB0_node.2
  rcases ht_step_si (lowerHT Φ) hacc1 h1a hB0_node.1 hB0_out with
    ⟨μ2, hs2, h2a, h2B0, h2l0, h2out⟩
  rw [h1_B0] at h2l0 h2out
  have hacc2 := ht_accept_step (lowerHT Φ) hs2
  have h2_c : μ2.val (.inr (.inl (f .c))) = .inr (.inl (f .out)) := by
    rw [h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .c _) (hne_raw_bit .c _),
        h1out _ (hDisjE .c) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
    exact hR .c
  have hc_si : ((lowerHT Φ).node (.inr (.inl (f .c)))).si = some (bitCore Φ v .l0) := by
    rw [hRawNode .c, htu_eq]; rfl
  have hc_out : μ2.val (.inr (.inl (f .c))) ∈ ((lowerHT Φ).node (.inr (.inl (f .c)))).outs := by
    rw [h2_c, hRawNode .c]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc2 h2l0 hc_si hc_out with
    ⟨μ3, hs3, h3l0, h3c, h3out_v, h3out⟩
  rw [h2_c] at h3out_v h3out
  have hacc3 := ht_accept_step (lowerHT Φ) hs3
  have h3_outside : ∀ z, ¬ (∃ r, .inr (.inl (f r)) = z) → ¬ isBit Φ z → z ≠ cE → μ3.val z = μ.val z := by
    intro z hzR hzB hzcE
    rw [h3out z (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩),
        h2out z (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)),
        h1out z hzcE (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩)]
  have h3_cE : μ3.val cE = .inr (.inl (f .ent)) := by
    rw [h3out cE (fun h => hNotBitE (h ▸ trivial)) (hDisjE .c).symm (hDisjE .out).symm,
        h2out cE (hDisjE .a).symm (fun h => hNotBitE (h ▸ trivial)) (fun h => hNotBitE (h ▸ trivial)),
        h1cE]
  have h3_ent : μ3.val (.inr (.inl (f .ent))) = cE := by
    rw [h3out _ (hne_raw_bit .ent _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
        h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit .ent _) (hne_raw_bit .ent _),
        h1ent]
  have h3_a : μ3.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h3out _ (hne_raw_bit .a _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
    exact h2a
  refine ⟨μ3, .head hs1 (.head hs2 (.single hs3)), hacc3,
    h3_cE, h3_ent, h3out_v, h3_outside, ?_⟩
  -- Phase 2: (ent, a) → (B 0, l0) → (c, out)
  intro μ4 hacc4 h4ent h4out _h4cO h4R h4Bits
  have h4_a : μ4.val (.inr (.inl (f .a))) = compBitRing Φ v 0 := by
    rw [h4R _ ⟨.a, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h), h3_a]
  have ha_si : ((lowerHT Φ).node (.inr (.inl (f .a)))).si = some (.inr (.inl (f .ent))) := by
    rw [hRawNode .a]; rfl
  have ha_out : μ4.val (.inr (.inl (f .a))) ∈ ((lowerHT Φ).node (.inr (.inl (f .a)))).outs := by
    rw [h4_a, hRawNode .a, htv_eq]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc4 h4ent ha_si ha_out with
    ⟨μ5, hs5, h5ent, h5a, h5B0, h5out⟩
  rw [h4_a] at h5B0 h5out
  have hacc5 := ht_accept_step (lowerHT Φ) hs5
  have h5_l0 : μ5.val (bitCore Φ v .l0) = .inr (.inl (f .c)) := by
    rw [h5out (bitCore Φ v .l0) (by simp) (by simp) hne_ring_l0,
        h4Bits (bitCore Φ v .l0) trivial, h3l0]
  have hl0_out : μ5.val (bitCore Φ v .l0) ∈ ((lowerHT Φ).node (bitCore Φ v .l0)).outs := by
    rw [h5_l0, HTNode.mem_outs_iff]; exact Or.inl hL0_node.2
  rcases ht_step_si (lowerHT Φ) hacc5 h5B0 hL0_node.1 hl0_out with
    ⟨μ6, hs6, h6B0, h6l0, h6c, h6out⟩
  rw [h5_l0] at h6c h6out
  have hacc6 := ht_accept_step (lowerHT Φ) hs6
  have h6_out : μ6.val (.inr (.inl (f .out))) = cO := by
    rw [h6out _ (hne_raw_bit .out _) (hne_raw_bit .out _) (fun h => by cases hEmbInj h),
        h5out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit .out _),
        h4out]
  have hout_si : ((lowerHT Φ).node (.inr (.inl (f .out)))).si = some (.inr (.inl (f .c))) := by
    rw [hRawNode .out]; rfl
  have hout_out : μ6.val (.inr (.inl (f .out))) ∈ ((lowerHT Φ).node (.inr (.inl (f .out)))).outs := by
    rw [h6_out, hRawNode .out]; simp [raw4HTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc6 h6c hout_si hout_out with
    ⟨μ7, hs7, h7c, h7out_v, h7cO, h7out⟩
  rw [h6_out] at h7cO h7out
  have hacc7 := ht_accept_step (lowerHT Φ) hs7
  refine ⟨μ7, .head hs5 (.head hs6 (.single hs7)), hacc7, h7cO, ?_, ?_, ?_⟩
  · rintro z ⟨r, rfl⟩
    have hex : ∃ w, (Sum.inr (Sum.inl (f w)) : LowerCoreV Φ) = .inr (.inl (f r)) := ⟨r, rfl⟩
    dsimp only; rw [dif_pos hex, hEmbInj hex.choose_spec]
    cases r with
    | ent =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .ent),
            h6out _ (hne_raw_bit .ent _) (hne_raw_bit .ent _) (fun h => by cases hEmbInj h), h5ent]; rfl
    | a =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO .a),
            h6out _ (hne_raw_bit .a _) (hne_raw_bit .a _) (fun h => by cases hEmbInj h), h5a]; rfl
    | c => exact h7c
    | out => exact h7out_v
    | sr s =>
        rw [h7out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hDisjO (.sr s)),
            h6out _ (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h),
            h5out _ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _),
            h4R _ ⟨.sr s, rfl⟩ (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h3out _ (hne_raw_bit (.sr s) _) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h),
            h2out _ (fun h => by cases hEmbInj h) (hne_raw_bit (.sr s) _) (hne_raw_bit (.sr s) _),
            h1out _ (hDisjE (.sr s)) (fun h => by cases hEmbInj h) (fun h => by cases hEmbInj h)]
        exact hR (.sr s)
  · intro w b
    have hupd : Function.update a v true = a := Function.update_eq_self_iff.mpr hval.symm
    rw [hupd]
    change μ7.val (bitCore Φ w b) = _
    by_cases hB0 : bitCore Φ w b = compBitRing Φ v 0
    · rw [hB0, h7out (compBitRing Φ v 0) (by simp [compBitRing]) (by simp [compBitRing]) (fun h => hNotBitO (h ▸ trivial)), h6B0]
      simp only [compBitRing, bitCore, Sum.inr.injEq, Sigma.mk.inj_iff] at hB0
      rcases hB0 with ⟨rfl, hb⟩
      have hb' := eq_of_heq hb; subst hb'
      rw [hval]; simp [bitCore, bitPartner, ringFin]
    · by_cases hL0 : bitCore Φ w b = bitCore Φ v .l0
      · rw [hL0, h7out (bitCore Φ v .l0) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)), h6l0]
        simp only [bitCore, Sum.inr.injEq, Sigma.mk.inj_iff] at hL0
        rcases hL0 with ⟨rfl, hb⟩
        have hb' := eq_of_heq hb; subst hb'
        rw [hval]; simp [compBitRing, bitCore, bitPartner, ringFin]
      · rw [h7out (bitCore Φ w b) (by simp) (by simp) (fun h => hNotBitO (h ▸ trivial)),
            h6out (bitCore Φ w b) hB0 hL0 (by simp),
            h5out (bitCore Φ w b) (by simp) (by simp) hB0,
            h4Bits (bitCore Φ w b) trivial,
            h3out (bitCore Φ w b) hL0 (by simp) (by simp),
            h2out (bitCore Φ w b) (by simp) hB0 hL0,
            h1out (bitCore Φ w b) (fun h => hNotBitE (h ▸ trivial)) (by simp) (by simp)]
        exact hBits w b
  · intro z hzR hzB hzcO
    rw [h7out z (fun h => hzR ⟨.c, h.symm⟩) (fun h => hzR ⟨.out, h.symm⟩) hzcO,
        h6out z (fun h => hzB (h ▸ trivial)) (fun h => hzB (h ▸ trivial)) (fun h => hzR ⟨.c, h.symm⟩),
        h5out z (fun h => hzR ⟨.ent, h.symm⟩) (fun h => hzR ⟨.a, h.symm⟩) (fun h => hzB (h ▸ trivial))]

/-- Unified `TwoPhase` lemma for `Raw4V` on `.f01` (works for both `a v = false` and `a v = true`). -/
theorem raw4_twoPhase_f01_any (Φ : QBF) (v : Fin Φ.qprefix.length)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v .f01 0 = some f)
    (cE cO : LowerCoreV Φ)
    (hRawNode : ∀ r : Raw4V, (lowerHT Φ).node (.inr (.inl (f r))) =
      raw4HTNode (fun r => .inr (.inl (f r))) cE cO
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).1)
        (bitCore Φ v (lowerPortTargets Φ v .f01 0).2) r)
    (hNotBitE : ¬ isBit Φ cE) (hNotBitO : ¬ isBit Φ cO)
    (hDisjE : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cE)
    (hDisjO : ∀ r, (Sum.inr (Sum.inl (f r)) : LowerCoreV Φ) ≠ cO)
    (a : Fin Φ.qprefix.length → Bool) :
    TwoPhase Φ (fun z => ∃ r : Raw4V, .inr (.inl (f r)) = z)
      (.inr (.inl (f .ent))) (.inr (.inl (f .out))) cE cO
      (fun z => if h : ∃ r, .inr (.inl (f r)) = z then .inr (.inl (f (raw4Partner h.choose))) else z)
      a (Function.update a v true) := by
  cases hval : a v with
  | false => exact raw4_twoPhase_f01 Φ v f hf cE cO hRawNode hNotBitE hNotBitO hDisjE hDisjO a hval
  | true => exact raw4_twoPhase_f01_true Φ v f hf cE cO hRawNode hNotBitE hNotBitO hDisjE hDisjO a hval
/-! ### Section 4: Structural induction (`mod_twoPhaseClean`) and completeness (`lower_completeness`) -/

abbrev compLowerBitTargets (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) :
    LowerCoreV Φ × LowerCoreV Φ :=
  (bitCore Φ v (lowerPortTargets Φ v k s).1, bitCore Φ v (lowerPortTargets Φ v k s).2)

def modRegion {Φ : QBF} {M : Prog Φ.qprefix.length}
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ)) : LowerCoreV Φ → Prop :=
  fun z => ∃ u : LowerModV M, .inr (.inl (emb u)) = z

noncomputable def modInit {Φ : QBF} {M : Prog Φ.qprefix.length}
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ)) : LowerCoreV Φ → LowerCoreV Φ :=
  fun z =>
    if h : ∃ u : LowerModV M, .inr (.inl (emb u)) = z then
      .inr (.inl (emb (modPartner M h.choose)))
    else z

theorem modInit_apply {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    (hInj : Function.Injective emb) (u : LowerModV M) :
    modInit emb (.inr (.inl (emb u))) = .inr (.inl (emb (modPartner M u))) := by
  unfold modInit
  have hex : ∃ w : LowerModV M, (Sum.inr (Sum.inl (emb w)) : LowerCoreV Φ) = .inr (.inl (emb u)) :=
    ⟨u, rfl⟩
  rw [dif_pos hex]
  rw [hInj (Sum.inl.inj (Sum.inr.inj hex.choose_spec))]

theorem LowerModV.ent_ne_out {n : ℕ} (M : Prog n) : LowerModV.ent M ≠ LowerModV.out M := by
  cases M <;> intro h <;> simp [LowerModV.ent, LowerModV.out] at h <;> cases h

theorem port_slot_valid_of_lookup (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v k s = some f) :
    (k = .f01 ∧ s = 0) ∨ (k = .f10 ∧ s = 0) ∨
      ∃ (hs : s < (lowerBitReads Φ v).length),
        k = if ((lowerBitReads Φ v)[s]'hs).pol then .r1 else .r0 := by
  have hmem : (v, k, s) ∈ progPorts (lowerCompileProg Φ) :=
    (lowerPortLookup_isSome_iff (lowerCompileProg Φ) v k s).mp (by rw [hf]; rfl)
  exact (mem_progPorts_compileProg_iff Φ v k s).mp hmem

/-- `TwoPhaseClean` composition for the `.forallVar` gadget, given `TwoPhaseClean` for `body` on
both iterations (`a → a1` and `update a1 v true → a3`). -/
theorem forallVar_twoPhaseClean (Φ : QBF) (v : Fin Φ.qprefix.length) (s0 s1 : ℕ)
    (body : Prog Φ.qprefix.length)
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (hEmbInj : Function.Injective emb)
    (caller ret : LowerCoreV Φ)
    (hNode : ∀ u : LowerModV (.forallVar v s0 s1 body),
      (lowerHT Φ).node (.inr (.inl (emb u))) =
        modHTNode (compLowerBitTargets Φ) (.forallVar v s0 s1 body)
          (fun x => .inr (.inl (emb x))) caller ret u)
    (hNotBitC : ¬ isBit Φ caller) (_hNotBitR : ¬ isBit Φ ret)
    (hDisjC : ∀ u, (Sum.inr (Sum.inl (emb u)) : LowerCoreV Φ) ≠ caller)
    (hDisjR : ∀ u, (Sum.inr (Sum.inl (emb u)) : LowerCoreV Φ) ≠ ret)
    (hP0 : lowerPortLookup (lowerCompileProg Φ) v .r0 s0 =
      some (fun r => emb (.inr (.inr (.inl (.p0, r))))))
    (hP1 : lowerPortLookup (lowerCompileProg Φ) v .r1 s1 =
      some (fun r => emb (.inr (.inr (.inl (.p1, r))))))
    (hP2 : lowerPortLookup (lowerCompileProg Φ) v .f01 0 =
      some (fun r => emb (.inr (.inr (.inl (.p2, r))))))
    (hP3 : lowerPortLookup (lowerCompileProg Φ) v .f10 0 =
      some (fun r => emb (.inr (.inr (.inl (.p3, r))))))
    (a a1 a3 : Fin Φ.qprefix.length → Bool)
    (ha1 : a1 v = false) (ha3 : a3 v = true)
    (hBody1 : TwoPhaseClean Φ
      (modRegion (fun x => emb (.inr (.inr (.inr x)))))
      (.inr (.inl (emb (.inr (.inr (.inr (LowerModV.ent body)))))))
      (.inr (.inl (emb (.inr (.inr (.inr (LowerModV.out body)))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .O))))))
      (modInit (fun x => emb (.inr (.inr (.inr x))))) a a1)
    (hBody2 : TwoPhaseClean Φ
      (modRegion (fun x => emb (.inr (.inr (.inr x)))))
      (.inr (.inl (emb (.inr (.inr (.inr (LowerModV.ent body)))))))
      (.inr (.inl (emb (.inr (.inr (.inr (LowerModV.out body)))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .O))))))
      (modInit (fun x => emb (.inr (.inr (.inr x))))) (Function.update a1 v true) a3) :
    TwoPhaseClean Φ (modRegion emb)
      (.inr (.inl (emb (LowerModV.ent (.forallVar v s0 s1 body)))))
      (.inr (.inl (emb (LowerModV.out (.forallVar v s0 s1 body)))))
      caller ret (modInit emb) a (Function.update a3 v false) := by
  let embCtrl : ForallCtrlV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inl u)))
  let embC (idx : ForallCallIdx) : CallV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inr (.inl (idx, u)))))
  let embR (idx : ForallRawIdx) : Raw4V → LowerCoreV Φ := fun u => .inr (.inl (emb (.inr (.inr (.inl (idx, u))))))
  let embBMod : LowerModV body → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inr (.inr u)))
  let embB : LowerModV body → LowerCoreV Φ := fun u => .inr (.inl (embBMod u))
  have hEmbCoreInj : Function.Injective (fun x : LowerModV (.forallVar v s0 s1 body) =>
      (Sum.inr (Sum.inl (emb x)) : LowerCoreV Φ)) :=
    fun _ _ h => hEmbInj (Sum.inl.inj (Sum.inr.inj h))
  have hEmbCInj : ∀ idx, Function.Injective (embC idx) := fun idx _ _ h => by
    have := hEmbCoreInj h; cases this; rfl
  have hEmbRInj : ∀ idx, Function.Injective (embR idx) := fun idx _ _ h => by
    have := hEmbCoreInj h; cases this; rfl
  have hEmbBModInj : Function.Injective embBMod := fun _ _ h => by
    have := hEmbInj h; cases this; rfl
  -- 1. `cb` wrappers for iteration 1 (a → a1) and iteration 2 (update a1 v true → a3)
  let R_cb : LowerCoreV Φ → Prop :=
    fun z => (∃ u : CallV, embC .cb u = z) ∨ modRegion embBMod z
  let init_cb : LowerCoreV Φ → LowerCoreV Φ :=
    fun z => if h : ∃ u : CallV, embC .cb u = z then embC .cb (callPartner h.choose) else modInit embBMod z
  have hcb1 : TwoPhaseClean Φ R_cb (embC .cb (.logic .A)) (embC .cb (.logic .B))
      (embCtrl .di) (embCtrl .be) init_cb a a1 :=
    call_compose Φ (embC .cb) (hEmbCInj .cb) (embCtrl .di)
      (embB (LowerModV.ent body)) (embB (LowerModV.out body)) (embCtrl .be)
      (fun u => hNode (.inr (.inl (.cb, u))))
      (modRegion embBMod) (modInit embBMod) a a1
      ⟨LowerModV.ent body, rfl⟩ ⟨LowerModV.out body, rfl⟩
      (fun h => LowerModV.ent_ne_out body (hEmbBModInj (Sum.inl.inj (Sum.inr.inj h))))
      (fun u _ ⟨b, hb⟩ h => by have := hEmbCoreInj (h.trans hb.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hb⟩ => by rw [← hb]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (TwoPhaseClean.toTwoPhase Φ (by rintro _ ⟨_, rfl⟩; exact id) id hBody1)
  have hcb2 : TwoPhaseClean Φ R_cb (embC .cb (.logic .A)) (embC .cb (.logic .B))
      (embCtrl .di) (embCtrl .be) init_cb (Function.update a1 v true) a3 :=
    call_compose Φ (embC .cb) (hEmbCInj .cb) (embCtrl .di)
      (embB (LowerModV.ent body)) (embB (LowerModV.out body)) (embCtrl .be)
      (fun u => hNode (.inr (.inl (.cb, u))))
      (modRegion embBMod) (modInit embBMod) (Function.update a1 v true) a3
      ⟨LowerModV.ent body, rfl⟩ ⟨LowerModV.out body, rfl⟩
      (fun h => LowerModV.ent_ne_out body (hEmbBModInj (Sum.inl.inj (Sum.inr.inj h))))
      (fun u _ ⟨b, hb⟩ h => by have := hEmbCoreInj (h.trans hb.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hb⟩ => by rw [← hb]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (TwoPhaseClean.toTwoPhase Φ (by rintro _ ⟨_, rfl⟩; exact id) id hBody2)
  -- 2. `p0` (read 0 at a1) and `p1` (read 1 at a3)
  let R_p0 : LowerCoreV Φ → Prop :=
    fun z => (∃ u : CallV, embC .p0 u = z) ∨ (∃ r : Raw4V, embR .p0 r = z)
  let init_p0 : LowerCoreV Φ → LowerCoreV Φ :=
    fun z => if h : ∃ u : CallV, embC .p0 u = z then embC .p0 (callPartner h.choose)
      else if h : ∃ r : Raw4V, embR .p0 r = z then embR .p0 (raw4Partner h.choose) else z
  have hRaw_p0 : TwoPhase Φ (fun z => ∃ r : Raw4V, embR .p0 r = z)
      (embR .p0 .ent) (embR .p0 .out) (embC .p0 (.logic .E)) (embC .p0 (.logic .O))
      (fun z => if h : ∃ r : Raw4V, embR .p0 r = z then embR .p0 (raw4Partner h.choose) else z)
      a1 a1 :=
    raw4_twoPhase_read Φ v false s0 _ hP0
      (embC .p0 (.logic .E)) (embC .p0 (.logic .O))
      (fun r => hNode (.inr (.inr (.inl (.p0, r))))) id id
      (fun r h => by have := hEmbCoreInj h; cases this)
      (fun r h => by have := hEmbCoreInj h; cases this) a1 ha1
  have hp0 : TwoPhaseClean Φ R_p0 (embC .p0 (.logic .A)) (embC .p0 (.logic .B))
      (embCtrl .bi) (embC .c1 (.logic .O)) init_p0 a1 a1 :=
    call_compose Φ (embC .p0) (hEmbCInj .p0) (embCtrl .bi)
      (embR .p0 .ent) (embR .p0 .out) (embC .c1 (.logic .O))
      (fun u => hNode (.inr (.inl (.p0, u))))
      (fun z => ∃ r : Raw4V, embR .p0 r = z)
      (fun z => if h : ∃ r : Raw4V, embR .p0 r = z then embR .p0 (raw4Partner h.choose) else z)
      a1 a1 ⟨.ent, rfl⟩ ⟨.out, rfl⟩
      (fun h => by have := hEmbCoreInj h; cases this)
      (fun u _ ⟨r, hr⟩ h => by have := hEmbCoreInj (h.trans hr.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hr⟩ => by rw [← hr]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id hRaw_p0
  let R_p1 : LowerCoreV Φ → Prop :=
    fun z => (∃ u : CallV, embC .p1 u = z) ∨ (∃ r : Raw4V, embR .p1 r = z)
  let init_p1 : LowerCoreV Φ → LowerCoreV Φ :=
    fun z => if h : ∃ u : CallV, embC .p1 u = z then embC .p1 (callPartner h.choose)
      else if h : ∃ r : Raw4V, embR .p1 r = z then embR .p1 (raw4Partner h.choose) else z
  have hRaw_p1 : TwoPhase Φ (fun z => ∃ r : Raw4V, embR .p1 r = z)
      (embR .p1 .ent) (embR .p1 .out) (embC .p1 (.logic .E)) (embC .p1 (.logic .O))
      (fun z => if h : ∃ r : Raw4V, embR .p1 r = z then embR .p1 (raw4Partner h.choose) else z)
      a3 a3 :=
    raw4_twoPhase_read Φ v true s1 _ hP1
      (embC .p1 (.logic .E)) (embC .p1 (.logic .O))
      (fun r => hNode (.inr (.inr (.inl (.p1, r))))) id id
      (fun r h => by have := hEmbCoreInj h; cases this)
      (fun r h => by have := hEmbCoreInj h; cases this) a3 ha3
  have hp1 : TwoPhaseClean Φ R_p1 (embC .p1 (.logic .A)) (embC .p1 (.logic .B))
      (embCtrl .bi) (embC .c3 (.logic .O)) init_p1 a3 a3 :=
    call_compose Φ (embC .p1) (hEmbCInj .p1) (embCtrl .bi)
      (embR .p1 .ent) (embR .p1 .out) (embC .c3 (.logic .O))
      (fun u => hNode (.inr (.inl (.p1, u))))
      (fun z => ∃ r : Raw4V, embR .p1 r = z)
      (fun z => if h : ∃ r : Raw4V, embR .p1 r = z then embR .p1 (raw4Partner h.choose) else z)
      a3 a3 ⟨.ent, rfl⟩ ⟨.out, rfl⟩
      (fun h => by have := hEmbCoreInj h; cases this)
      (fun u _ ⟨r, hr⟩ h => by have := hEmbCoreInj (h.trans hr.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hr⟩ => by rw [← hr]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id hRaw_p1
  -- 3. `p2` (f01 at a1) and `p3` (f10 at a3)
  have hRaw_p2 : TwoPhase Φ (fun z => ∃ r : Raw4V, embR .p2 r = z)
      (embR .p2 .ent) (embR .p2 .out) (embC .c2 (.logic .E)) (embC .c2 (.logic .O))
      (fun z => if h : ∃ r : Raw4V, embR .p2 r = z then embR .p2 (raw4Partner h.choose) else z)
      a1 (Function.update a1 v true) :=
    raw4_twoPhase_f01_any Φ v _ hP2 (embC .c2 (.logic .E)) (embC .c2 (.logic .O))
      (fun r => hNode (.inr (.inr (.inl (.p2, r))))) id id
      (fun r h => by have := hEmbCoreInj h; cases this)
      (fun r h => by have := hEmbCoreInj h; cases this) a1
  have hRaw_p3 : TwoPhase Φ (fun z => ∃ r : Raw4V, embR .p3 r = z)
      (embR .p3 .ent) (embR .p3 .out) (embC .c4 (.logic .E)) (embC .c4 (.logic .O))
      (fun z => if h : ∃ r : Raw4V, embR .p3 r = z then embR .p3 (raw4Partner h.choose) else z)
      a3 (Function.update a3 v false) :=
    raw4_twoPhase_f10 Φ v _ hP3 (embC .c4 (.logic .E)) (embC .c4 (.logic .O))
      (fun r => hNode (.inr (.inr (.inl (.p3, r))))) id id
      (fun r h => by have := hEmbCoreInj h; cases this)
      (fun r h => by have := hEmbCoreInj h; cases this) a3 ha3
  -- 4. Compose callee for `c1` (`(de,di) ; cb ; (be,bi) ; p0`) and callee for `c3` (`(de,di) ; cb ; (be,bi) ; p1`)
  have hde_c1 : TwoPhaseClean Φ (fun z => z = embCtrl .de ∨ z = embCtrl .di)
      (embCtrl .de) (embCtrl .di) (embC .c1 (.logic .E)) (embC .cb (.logic .A))
      (fun z => if z = embCtrl .de then embCtrl .di else embCtrl .de) a a :=
    pair_twoPhaseClean Φ (embCtrl .de) (embCtrl .di) (embC .c1 (.logic .E)) (embC .cb (.logic .A)) a
      (fun h => by have := hEmbCoreInj h; cases this)
      id id id
      (Or.inl ⟨by rw [hNode (.inl .de)]; rfl,
        by rw [hNode (.inl .de)]; simp [modHTNode, HTNode.outs, optToList, embCtrl]⟩)
      (Or.inl ⟨by rw [hNode (.inl .di)]; rfl,
        by rw [hNode (.inl .di)]; simp [modHTNode, HTNode.outs, optToList, embC]⟩)
  have hde_c3 : TwoPhaseClean Φ (fun z => z = embCtrl .de ∨ z = embCtrl .di)
      (embCtrl .de) (embCtrl .di) (embC .c3 (.logic .E)) (embC .cb (.logic .A))
      (fun z => if z = embCtrl .de then embCtrl .di else embCtrl .de)
      (Function.update a1 v true) (Function.update a1 v true) :=
    pair_twoPhaseClean Φ (embCtrl .de) (embCtrl .di) (embC .c3 (.logic .E)) (embC .cb (.logic .A))
      (Function.update a1 v true)
      (fun h => by have := hEmbCoreInj h; cases this)
      id id id
      (Or.inr ⟨by rw [hNode (.inl .de)]; rfl, by rw [hNode (.inl .de)]; rfl⟩)
      (Or.inl ⟨by rw [hNode (.inl .di)]; rfl,
        by rw [hNode (.inl .di)]; simp [modHTNode, HTNode.outs, optToList, embC]⟩)
  have hbe_p0 : TwoPhaseClean Φ (fun z => z = embCtrl .be ∨ z = embCtrl .bi)
      (embCtrl .be) (embCtrl .bi) (embC .cb (.logic .B)) (embC .p0 (.logic .A))
      (fun z => if z = embCtrl .be then embCtrl .bi else embCtrl .be) a1 a1 :=
    pair_twoPhaseClean Φ (embCtrl .be) (embCtrl .bi) (embC .cb (.logic .B)) (embC .p0 (.logic .A)) a1
      (fun h => by have := hEmbCoreInj h; cases this)
      id id id
      (Or.inl ⟨by rw [hNode (.inl .be)]; rfl,
        by rw [hNode (.inl .be)]; simp [modHTNode, HTNode.outs, optToList, embCtrl]⟩)
      (Or.inl ⟨by rw [hNode (.inl .bi)]; rfl,
        by rw [hNode (.inl .bi)]; simp [modHTNode, HTNode.outs, optToList, embC]⟩)
  have hbe_p1 : TwoPhaseClean Φ (fun z => z = embCtrl .be ∨ z = embCtrl .bi)
      (embCtrl .be) (embCtrl .bi) (embC .cb (.logic .B)) (embC .p1 (.logic .A))
      (fun z => if z = embCtrl .be then embCtrl .bi else embCtrl .be) a3 a3 :=
    pair_twoPhaseClean Φ (embCtrl .be) (embCtrl .bi) (embC .cb (.logic .B)) (embC .p1 (.logic .A)) a3
      (fun h => by have := hEmbCoreInj h; cases this)
      id id id
      (Or.inl ⟨by rw [hNode (.inl .be)]; rfl,
        by rw [hNode (.inl .be)]; simp [modHTNode, HTNode.outs, optToList, embCtrl]⟩)
      (Or.inl ⟨by rw [hNode (.inl .bi)]; rfl,
        by rw [hNode (.inl .bi)]; simp [modHTNode, HTNode.outs, optToList, embC]⟩)
  -- Helper: check `modInit emb` agrees with each sub-component's init
  have hModInit_ctrl : ∀ c : ForallCtrlV, modInit emb (embCtrl c) = embCtrl (forallCtrlPartner c) :=
    fun c => modInit_apply hEmbInj (.inl c)
  have hModInit_C : ∀ idx (u : CallV), modInit emb (embC idx u) = embC idx (callPartner u) :=
    fun idx u => modInit_apply hEmbInj (.inr (.inl (idx, u)))
  have hModInit_R : ∀ idx (r : Raw4V), modInit emb (embR idx r) = embR idx (raw4Partner r) :=
    fun idx r => modInit_apply hEmbInj (.inr (.inr (.inl (idx, r))))
  have hModInit_B : ∀ b : LowerModV body, modInit emb (embB b) = embB (modPartner body b) :=
    fun b => modInit_apply hEmbInj (.inr (.inr (.inr b)))
  -- Combine `((de,di) ; cb)` then `; ((be,bi) ; p0)` for c1, and `; ((be,bi) ; p1)` for c3
  have hDisj_de_cb : ∀ x, (x = embCtrl .de ∨ x = embCtrl .di) → ¬ R_cb x := by
    rintro x (rfl | rfl) (⟨u, hu⟩ | ⟨b, hb⟩) <;> (have := hEmbCoreInj (by assumption); cases this)
  have hDisj_be_p0 : ∀ x, (x = embCtrl .be ∨ x = embCtrl .bi) → ¬ R_p0 x := by
    rintro x (rfl | rfl) (⟨u, hu⟩ | ⟨r, hr⟩) <;> (have := hEmbCoreInj (by assumption); cases this)
  have hDisj_be_p1 : ∀ x, (x = embCtrl .be ∨ x = embCtrl .bi) → ¬ R_p1 x := by
    rintro x (rfl | rfl) (⟨u, hu⟩ | ⟨r, hr⟩) <;> (have := hEmbCoreInj (by assumption); cases this)
  have hDisj_left_right0 : ∀ x, ((x = embCtrl .de ∨ x = embCtrl .di) ∨ R_cb x) →
      ¬ ((x = embCtrl .be ∨ x = embCtrl .bi) ∨ R_p0 x) := by
    rintro x ((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) ((h | h) | (⟨u', h⟩ | ⟨r', h⟩)) <;>
      (have := hEmbCoreInj h; cases this)
  have hDisj_left_right1 : ∀ x, ((x = embCtrl .de ∨ x = embCtrl .di) ∨ R_cb x) →
      ¬ ((x = embCtrl .be ∨ x = embCtrl .bi) ∨ R_p1 x) := by
    rintro x ((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) ((h | h) | (⟨u', h⟩ | ⟨r', h⟩)) <;>
      (have := hEmbCoreInj h; cases this)
  have hNB_cb : ∀ x, R_cb x → ¬ isBit Φ x := by
    rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact id
  have hNB_p0 : ∀ x, R_p0 x → ¬ isBit Φ x := by
    rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact id
  have hNB_p1 : ∀ x, R_p1 x → ¬ isBit Φ x := by
    rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact id
  have hLeft1 := seq_clean_compose Φ _ R_cb
    (embCtrl .de) (embCtrl .di) (embC .cb (.logic .A)) (embC .cb (.logic .B))
    (embC .c1 (.logic .E)) (embCtrl .be) _ init_cb a a a1
    (Or.inl rfl) (Or.inr rfl) (Or.inl ⟨.logic .A, rfl⟩) (Or.inl ⟨.logic .B, rfl⟩)
    hDisj_de_cb
    (fun _ h => by rcases h with rfl | rfl <;> exact id) hNB_cb
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this))
    hde_c1 hcb1
  have hRight0 := seq_clean_compose Φ _ R_p0
    (embCtrl .be) (embCtrl .bi) (embC .p0 (.logic .A)) (embC .p0 (.logic .B))
    (embC .cb (.logic .B)) (embC .c1 (.logic .O)) _ init_p0 a1 a1 a1
    (Or.inl rfl) (Or.inr rfl) (Or.inl ⟨.logic .A, rfl⟩) (Or.inl ⟨.logic .B, rfl⟩)
    hDisj_be_p0
    (fun _ h => by rcases h with rfl | rfl <;> exact id) hNB_p0
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this))
    hbe_p0 hp0
  have hCal1_raw := seq_clean_compose Φ _ _
    (embCtrl .de) (embC .cb (.logic .B)) (embCtrl .be) (embC .p0 (.logic .B))
    (embC .c1 (.logic .E)) (embC .c1 (.logic .O)) _ _ a a1 a1
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inl ⟨.logic .B, rfl⟩))
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inl ⟨.logic .B, rfl⟩))
    hDisj_left_right0
    (fun _ h => by rcases h with (rfl | rfl) | h <;> [exact id; exact id; exact hNB_cb _ h])
    (fun _ h => by rcases h with (rfl | rfl) | h <;> [exact id; exact id; exact hNB_p0 _ h])
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    hLeft1 hRight0
  have hLeft3 := seq_clean_compose Φ _ R_cb
    (embCtrl .de) (embCtrl .di) (embC .cb (.logic .A)) (embC .cb (.logic .B))
    (embC .c3 (.logic .E)) (embCtrl .be) _ init_cb
    (Function.update a1 v true) (Function.update a1 v true) a3
    (Or.inl rfl) (Or.inr rfl) (Or.inl ⟨.logic .A, rfl⟩) (Or.inl ⟨.logic .B, rfl⟩)
    hDisj_de_cb
    (fun _ h => by rcases h with rfl | rfl <;> exact id) hNB_cb
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this))
    hde_c3 hcb2
  have hRight1 := seq_clean_compose Φ _ R_p1
    (embCtrl .be) (embCtrl .bi) (embC .p1 (.logic .A)) (embC .p1 (.logic .B))
    (embC .cb (.logic .B)) (embC .c3 (.logic .O)) _ init_p1 a3 a3 a3
    (Or.inl rfl) (Or.inr rfl) (Or.inl ⟨.logic .A, rfl⟩) (Or.inl ⟨.logic .B, rfl⟩)
    hDisj_be_p1
    (fun _ h => by rcases h with rfl | rfl <;> exact id) hNB_p1
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with h | h <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (have := hEmbCoreInj h; cases this))
    hbe_p1 hp1
  have hCal3_raw := seq_clean_compose Φ _ _
    (embCtrl .de) (embC .cb (.logic .B)) (embCtrl .be) (embC .p1 (.logic .B))
    (embC .c3 (.logic .E)) (embC .c3 (.logic .O)) _ _ (Function.update a1 v true) a3 a3
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inl ⟨.logic .B, rfl⟩))
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inl ⟨.logic .B, rfl⟩))
    hDisj_left_right1
    (fun _ h => by rcases h with (rfl | rfl) | h <;> [exact id; exact id; exact hNB_cb _ h])
    (fun _ h => by rcases h with (rfl | rfl) | h <;> [exact id; exact id; exact hNB_p1 _ h])
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this)) id
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    (fun h => by rcases h with (h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hEmbCoreInj h; cases this))
    hLeft3 hRight1
  -- Rewrite both callees cleanly to `modInit emb`
  let R_cal1 : LowerCoreV Φ → Prop := fun z =>
    ((z = embCtrl .de ∨ z = embCtrl .di) ∨ R_cb z) ∨ ((z = embCtrl .be ∨ z = embCtrl .bi) ∨ R_p0 z)
  let R_cal3 : LowerCoreV Φ → Prop := fun z =>
    ((z = embCtrl .de ∨ z = embCtrl .di) ∨ R_cb z) ∨ ((z = embCtrl .be ∨ z = embCtrl .bi) ∨ R_p1 z)
  have hCal1_init : ∀ x, R_cal1 x →
      (@ite _ ((x = embCtrl .de ∨ x = embCtrl .di) ∨ R_cb x) (Classical.propDecidable _)
        (@ite _ (x = embCtrl .de ∨ x = embCtrl .di) (Classical.propDecidable _)
          (if x = embCtrl .de then embCtrl .di else embCtrl .de) (init_cb x))
        (@ite _ (x = embCtrl .be ∨ x = embCtrl .bi) (Classical.propDecidable _)
          (if x = embCtrl .be then embCtrl .bi else embCtrl .be) (init_p0 x))) = modInit emb x := by
    intro x hx
    rcases hx with ((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) | ((rfl | rfl) | (⟨u, rfl⟩ | ⟨r, rfl⟩))
    · simp [hModInit_ctrl, forallCtrlPartner]
    · simp [hModInit_ctrl, forallCtrlPartner, show embCtrl .di ≠ embCtrl .de from fun h => by have := hEmbCoreInj h; cases this]
    · have h1 : ¬ (embC .cb u = embCtrl .de ∨ embC .cb u = embCtrl .di) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ∃ w, embC .cb w = embC .cb u := ⟨u, rfl⟩
      simp only [h1, false_or, R_cb, h2, true_or, ↓reduceIte, init_cb, ↓reduceDIte, hModInit_C]
      rw [hEmbCInj .cb h2.choose_spec]
    · have h1 : ¬ (Sum.inr (Sum.inl (embBMod b)) = embCtrl .de ∨ Sum.inr (Sum.inl (embBMod b)) = embCtrl .di) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ¬ ∃ w, embC .cb w = Sum.inr (Sum.inl (embBMod b)) := by rintro ⟨w, h⟩; have := hEmbCoreInj h; cases this
      have h3 : modRegion embBMod (Sum.inr (Sum.inl (embBMod b))) := ⟨b, rfl⟩
      simp only [h1, R_cb, h2, h3, or_true, ↓reduceIte, ↓reduceDIte, init_cb]
      rw [hModInit_B b]
      exact modInit_apply hEmbBModInj b
    · have hno : ¬ ((embCtrl .be = embCtrl .de ∨ embCtrl .be = embCtrl .di) ∨ R_cb (embCtrl .be)) :=
        fun h => hDisj_left_right0 _ h (Or.inl (Or.inl rfl))
      simp [hno, hModInit_ctrl, forallCtrlPartner]
    · have hno : ¬ ((embCtrl .bi = embCtrl .de ∨ embCtrl .bi = embCtrl .di) ∨ R_cb (embCtrl .bi)) :=
        fun h => hDisj_left_right0 _ h (Or.inl (Or.inr rfl))
      simp [hno, hModInit_ctrl, forallCtrlPartner, show embCtrl .bi ≠ embCtrl .be from fun h => by have := hEmbCoreInj h; cases this]
    · have hno : ¬ ((embC .p0 u = embCtrl .de ∨ embC .p0 u = embCtrl .di) ∨ R_cb (embC .p0 u)) :=
        fun h => hDisj_left_right0 _ h (Or.inr (Or.inl ⟨u, rfl⟩))
      have h1 : ¬ (embC .p0 u = embCtrl .be ∨ embC .p0 u = embCtrl .bi) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ∃ w, embC .p0 w = embC .p0 u := ⟨u, rfl⟩
      simp only [hno, h1, ↓reduceIte, init_p0, h2, ↓reduceDIte, hModInit_C]
      rw [hEmbCInj .p0 h2.choose_spec]
    · have hno : ¬ ((embR .p0 r = embCtrl .de ∨ embR .p0 r = embCtrl .di) ∨ R_cb (embR .p0 r)) :=
        fun h => hDisj_left_right0 _ h (Or.inr (Or.inr ⟨r, rfl⟩))
      have h1 : ¬ (embR .p0 r = embCtrl .be ∨ embR .p0 r = embCtrl .bi) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ¬ ∃ w, embC .p0 w = embR .p0 r := by rintro ⟨w, h⟩; have := hEmbCoreInj h; cases this
      have h3 : ∃ w, embR .p0 w = embR .p0 r := ⟨r, rfl⟩
      simp only [hno, h1, ↓reduceIte, init_p0, h2, h3, ↓reduceDIte, hModInit_R]
      rw [hEmbRInj _ h3.choose_spec]
  have hCal3_init : ∀ x, R_cal3 x →
      (@ite _ ((x = embCtrl .de ∨ x = embCtrl .di) ∨ R_cb x) (Classical.propDecidable _)
        (@ite _ (x = embCtrl .de ∨ x = embCtrl .di) (Classical.propDecidable _)
          (if x = embCtrl .de then embCtrl .di else embCtrl .de) (init_cb x))
        (@ite _ (x = embCtrl .be ∨ x = embCtrl .bi) (Classical.propDecidable _)
          (if x = embCtrl .be then embCtrl .bi else embCtrl .be) (init_p1 x))) = modInit emb x := by
    intro x hx
    rcases hx with ((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) | ((rfl | rfl) | (⟨u, rfl⟩ | ⟨r, rfl⟩))
    · simp [hModInit_ctrl, forallCtrlPartner]
    · simp [hModInit_ctrl, forallCtrlPartner, show embCtrl .di ≠ embCtrl .de from fun h => by have := hEmbCoreInj h; cases this]
    · have h1 : ¬ (embC .cb u = embCtrl .de ∨ embC .cb u = embCtrl .di) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ∃ w, embC .cb w = embC .cb u := ⟨u, rfl⟩
      simp only [h1, false_or, R_cb, h2, true_or, ↓reduceIte, init_cb, ↓reduceDIte, hModInit_C]
      rw [hEmbCInj .cb h2.choose_spec]
    · have h1 : ¬ (Sum.inr (Sum.inl (embBMod b)) = embCtrl .de ∨ Sum.inr (Sum.inl (embBMod b)) = embCtrl .di) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ¬ ∃ w, embC .cb w = Sum.inr (Sum.inl (embBMod b)) := by rintro ⟨w, h⟩; have := hEmbCoreInj h; cases this
      have h3 : modRegion embBMod (Sum.inr (Sum.inl (embBMod b))) := ⟨b, rfl⟩
      simp only [h1, R_cb, h2, h3, or_true, ↓reduceIte, ↓reduceDIte, init_cb]
      rw [hModInit_B b]
      exact modInit_apply hEmbBModInj b
    · have hno : ¬ ((embCtrl .be = embCtrl .de ∨ embCtrl .be = embCtrl .di) ∨ R_cb (embCtrl .be)) :=
        fun h => hDisj_left_right1 _ h (Or.inl (Or.inl rfl))
      simp [hno, hModInit_ctrl, forallCtrlPartner]
    · have hno : ¬ ((embCtrl .bi = embCtrl .de ∨ embCtrl .bi = embCtrl .di) ∨ R_cb (embCtrl .bi)) :=
        fun h => hDisj_left_right1 _ h (Or.inl (Or.inr rfl))
      simp [hno, hModInit_ctrl, forallCtrlPartner, show embCtrl .bi ≠ embCtrl .be from fun h => by have := hEmbCoreInj h; cases this]
    · have hno : ¬ ((embC .p1 u = embCtrl .de ∨ embC .p1 u = embCtrl .di) ∨ R_cb (embC .p1 u)) :=
        fun h => hDisj_left_right1 _ h (Or.inr (Or.inl ⟨u, rfl⟩))
      have h1 : ¬ (embC .p1 u = embCtrl .be ∨ embC .p1 u = embCtrl .bi) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ∃ w, embC .p1 w = embC .p1 u := ⟨u, rfl⟩
      simp only [hno, h1, ↓reduceIte, init_p1, h2, ↓reduceDIte, hModInit_C]
      rw [hEmbCInj .p1 h2.choose_spec]
    · have hno : ¬ ((embR .p1 r = embCtrl .de ∨ embR .p1 r = embCtrl .di) ∨ R_cb (embR .p1 r)) :=
        fun h => hDisj_left_right1 _ h (Or.inr (Or.inr ⟨r, rfl⟩))
      have h1 : ¬ (embR .p1 r = embCtrl .be ∨ embR .p1 r = embCtrl .bi) := by
        rintro (h | h) <;> (have := hEmbCoreInj h; cases this)
      have h2 : ¬ ∃ w, embC .p1 w = embR .p1 r := by rintro ⟨w, h⟩; have := hEmbCoreInj h; cases this
      have h3 : ∃ w, embR .p1 w = embR .p1 r := ⟨r, rfl⟩
      simp only [hno, h1, ↓reduceIte, init_p1, h2, h3, ↓reduceDIte, hModInit_R]
      rw [hEmbRInj _ h3.choose_spec]
  have hCal1 : TwoPhase Φ R_cal1 (embCtrl .de) (embC .p0 (.logic .B))
      (embC .c1 (.logic .E)) (embC .c1 (.logic .O)) (modInit emb) a a1 :=
    TwoPhaseClean.toTwoPhase Φ
      (by rintro x (((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩))) <;> exact id)
      id (twoPhaseClean_congr Φ (R2 := R_cal1) (init2 := modInit emb)
        (fun _ => Iff.rfl) hCal1_init hCal1_raw)
  have hCal3 : TwoPhase Φ R_cal3 (embCtrl .de) (embC .p1 (.logic .B))
      (embC .c3 (.logic .E)) (embC .c3 (.logic .O)) (modInit emb) (Function.update a1 v true) a3 :=
    TwoPhaseClean.toTwoPhase Φ
      (by rintro x (((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩))) <;> exact id)
      id (twoPhaseClean_congr Φ (R2 := R_cal3) (init2 := modInit emb)
        (fun _ => Iff.rfl) hCal3_init hCal3_raw)
  -- 5. Now chain c1 → c2 → c3 → c4 in Phase 1, and T4(c1) → T4(c2) → T4(c3) → T4(c4) in Phase 2.
  intro μ hacc hcal hμR hBits
  have hμC : ∀ idx u, μ.val (embC idx u) = embC idx (callPartner u) := fun idx u => by
    rw [hμR _ ⟨.inr (.inl (idx, u)), rfl⟩, hModInit_C]
  have hμCal1 : ∀ x, R_cal1 x → μ.val x = modInit emb x := by
    intro x hx
    apply hμR
    rcases hx with ((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) | ((rfl | rfl) | (⟨u, rfl⟩ | ⟨r, rfl⟩))
    · exact ⟨.inl .de, rfl⟩
    · exact ⟨.inl .di, rfl⟩
    · exact ⟨.inr (.inl (.cb, u)), rfl⟩
    · exact ⟨.inr (.inr (.inr b)), rfl⟩
    · exact ⟨.inl .be, rfl⟩
    · exact ⟨.inl .bi, rfl⟩
    · exact ⟨.inr (.inl (.p0, u)), rfl⟩
    · exact ⟨.inr (.inr (.inl (.p0, r))), rfl⟩
  -- Run c1
  have hDisj_c1_cal1 : ∀ u x, R_cal1 x → embC .c1 u ≠ x := by
    intro u x hx h
    rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
      (have := hEmbCoreInj h; cases this)
  have hNB_cal1 : ∀ x, R_cal1 x → ¬ isBit Φ x := by
    rintro x (((rfl | rfl) | h) | ((rfl | rfl) | h))
    · exact id
    · exact id
    · exact hNB_cb _ h
    · exact id
    · exact id
    · exact hNB_p0 _ h
  have hCal1_not_caller : ¬ R_cal1 caller := by
    rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩)))
    · exact hDisjC (.inl .de) h.symm
    · exact hDisjC (.inl .di) h.symm
    · exact hDisjC (.inr (.inl (.cb, _))) h
    · exact hDisjC (.inr (.inr (.inr _))) h
    · exact hDisjC (.inl .be) h.symm
    · exact hDisjC (.inl .bi) h.symm
    · exact hDisjC (.inr (.inl (.p0, _))) h
    · exact hDisjC (.inr (.inr (.inl (.p0, _)))) h
  rcases call_run_and_T4 Φ (embC .c1) (hEmbCInj .c1) caller (embCtrl .de) (embC .p0 (.logic .B))
      (embC .c2 (.logic .A)) (fun u => hNode (.inr (.inl (.c1, u))))
      R_cal1 (modInit emb) a a1
      (Or.inl (Or.inl (Or.inl rfl))) (Or.inr (Or.inr (Or.inl ⟨.logic .B, rfl⟩)))
      (fun h => by have := hEmbCoreInj h; cases this)
      hDisj_c1_cal1 (fun _ => id) hNB_cal1
      (fun u => hDisjC (.inr (.inl (.c1, u))))
      (fun u h => by have := hEmbCoreInj h; cases this)
      hCal1_not_caller hNotBitC hCal1 μ hacc hcal (hμC .c1) hμCal1 hBits with
    ⟨μ1, hR1, hacc1, h1cal, h1_c1A, h1_c1B, h1_cal1, h1Bits, h1out, hT4_c1⟩
  -- Run c2 (raw4 p2: a1 → update a1 v true)
  have h1_c2 : ∀ u, μ1.val (embC .c2 u) = embC .c2 (callPartner u) := fun u => by
    rw [h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (hDisjC (.inr (.inl (.c2, u))))]
    exact hμC .c2 u
  have h1_p2 : ∀ x, (∃ r : Raw4V, embR .p2 r = x) →
      μ1.val x = if h : ∃ r : Raw4V, embR .p2 r = x then embR .p2 (raw4Partner h.choose) else x := by
    rintro x ⟨r, rfl⟩
    rw [h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (hDisjC (.inr (.inr (.inl (.p2, r))))), hμR _ ⟨.inr (.inr (.inl (.p2, r))), rfl⟩, hModInit_R]
    have hex : ∃ w, embR .p2 w = embR .p2 r := ⟨r, rfl⟩
    rw [dif_pos hex]; rw [hEmbRInj _ hex.choose_spec]
  rcases call_run_and_T4 Φ (embC .c2) (hEmbCInj .c2) (embC .c1 (.logic .B))
      (embR .p2 .ent) (embR .p2 .out) (embC .c3 (.logic .A))
      (fun u => hNode (.inr (.inl (.c2, u))))
      (fun z => ∃ r : Raw4V, embR .p2 r = z)
      (fun z => if h : ∃ r : Raw4V, embR .p2 r = z then embR .p2 (raw4Partner h.choose) else z)
      a1 (Function.update a1 v true)
      ⟨.ent, rfl⟩ ⟨.out, rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun _ _ ⟨_, hr⟩ h => by have := hEmbCoreInj (h.trans hr.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hr⟩ => by rw [← hr]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id hRaw_p2 μ1 hacc1 h1_c1B h1_c2 h1_p2 h1Bits with
    ⟨μ2, hR2, hacc2, h2_c1B, h2_c2A, h2_c2B, h2_p2, h2Bits, h2out, hT4_c2⟩
  -- Run c3 (shared callee R_cal3: update a1 v true → a3)
  have h2_c3 : ∀ u, μ2.val (embC .c3 u) = embC .c3 (callPartner u) := fun u => by
    rw [h2out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this) id
      (fun h => by have := hEmbCoreInj h; cases this),
      h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (hDisjC (.inr (.inl (.c3, u))))]
    exact hμC .c3 u
  have h2_cal3 : ∀ x, R_cal3 x → μ2.val x = modInit emb x := by
    intro x hx
    have h2eq : μ2.val x = μ1.val x := by
      apply h2out
      · intro w h; rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
          (have := hEmbCoreInj h; cases this)
      · rintro ⟨_, h⟩; rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
          (have := hEmbCoreInj h; cases this)
      · rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;> exact id
      · intro h; rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
          (have := hEmbCoreInj h; cases this)
    rw [h2eq]
    rcases hx with hxL | (hxCtrl | hxP1)
    · exact h1_cal1 x (Or.inl hxL)
    · exact h1_cal1 x (Or.inr (Or.inl hxCtrl))
    · rcases hxP1 with ⟨u, rfl⟩ | ⟨r, rfl⟩
      · rw [h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
          (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
          id (hDisjC (.inr (.inl (.p1, u))))]
        exact hμR _ ⟨.inr (.inl (.p1, u)), rfl⟩
      · rw [h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
          (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
          id (hDisjC (.inr (.inr (.inl (.p1, r)))))]
        exact hμR _ ⟨.inr (.inr (.inl (.p1, r))), rfl⟩
  have hDisj_c3_cal3 : ∀ u x, R_cal3 x → embC .c3 u ≠ x := by
    intro u x hx h
    rcases hx with ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) | ((rfl | rfl) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;>
      (have := hEmbCoreInj h; cases this)
  have hNB_cal3 : ∀ x, R_cal3 x → ¬ isBit Φ x := by
    rintro x (((rfl | rfl) | h) | ((rfl | rfl) | h))
    · exact id
    · exact id
    · exact hNB_cb _ h
    · exact id
    · exact id
    · exact hNB_p1 _ h
  rcases call_run_and_T4 Φ (embC .c3) (hEmbCInj .c3) (embC .c2 (.logic .B))
      (embCtrl .de) (embC .p1 (.logic .B)) (embC .c4 (.logic .A))
      (fun u => hNode (.inr (.inl (.c3, u))))
      R_cal3 (modInit emb) (Function.update a1 v true) a3
      (Or.inl (Or.inl (Or.inl rfl))) (Or.inr (Or.inr (Or.inl ⟨.logic .B, rfl⟩)))
      (fun h => by have := hEmbCoreInj h; cases this)
      hDisj_c3_cal3 (fun _ => id) hNB_cal3
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id hCal3 μ2 hacc2 h2_c2B h2_c3 h2_cal3 h2Bits with
    ⟨μ3, hR3, hacc3, h3_c2B, h3_c3A, h3_c3B, h3_cal3, h3Bits, h3out, hT4_c3⟩
  -- Run c4 (raw4 p3: a3 → update a3 v false)
  have h3_c4 : ∀ u, μ3.val (embC .c4 u) = embC .c4 (callPartner u) := fun u => by
    rw [h3out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this),
      h2out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this) id (fun h => by have := hEmbCoreInj h; cases this),
      h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (hDisjC (.inr (.inl (.c4, u))))]
    exact hμC .c4 u
  have h3_p3 : ∀ x, (∃ r : Raw4V, embR .p3 r = x) →
      μ3.val x = if h : ∃ r : Raw4V, embR .p3 r = x then embR .p3 (raw4Partner h.choose) else x := by
    rintro x ⟨r, rfl⟩
    rw [h3out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this),
      h2out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this) id (fun h => by have := hEmbCoreInj h; cases this),
      h1out _ (fun w h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (hDisjC (.inr (.inr (.inl (.p3, r))))), hμR _ ⟨.inr (.inr (.inl (.p3, r))), rfl⟩, hModInit_R]
    have hex : ∃ w, embR .p3 w = embR .p3 r := ⟨r, rfl⟩
    rw [dif_pos hex]; rw [hEmbRInj _ hex.choose_spec]
  rcases call_run_and_T4 Φ (embC .c4) (hEmbCInj .c4) (embC .c3 (.logic .B))
      (embR .p3 .ent) (embR .p3 .out) ret
      (fun u => hNode (.inr (.inl (.c4, u))))
      (fun z => ∃ r : Raw4V, embR .p3 r = z)
      (fun z => if h : ∃ r : Raw4V, embR .p3 r = z then embR .p3 (raw4Partner h.choose) else z)
      a3 (Function.update a3 v false)
      ⟨.ent, rfl⟩ ⟨.out, rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun _ _ ⟨_, hr⟩ h => by have := hEmbCoreInj (h.trans hr.symm); cases this)
      (fun _ => id) (fun _ ⟨_, hr⟩ => by rw [← hr]; exact id)
      (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun u => hDisjR (.inr (.inl (.c4, u))))
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id hRaw_p3 μ3 hacc3 h3_c3B h3_c4 h3_p3 h3Bits with
    ⟨μ4, hR4, hacc4, h4_c3B, h4_c4A, h4_c4B, h4_p3, h4Bits, h4out, hT4_c4⟩
  -- Phase 1 postconditions for μ4
  have hCal3_not_caller : ¬ R_cal3 caller := by
    rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩)))
    · exact hDisjC (.inl .de) h.symm
    · exact hDisjC (.inl .di) h.symm
    · exact hDisjC (.inr (.inl (.cb, _))) h
    · exact hDisjC (.inr (.inr (.inr _))) h
    · exact hDisjC (.inl .be) h.symm
    · exact hDisjC (.inl .bi) h.symm
    · exact hDisjC (.inr (.inl (.p1, _))) h
    · exact hDisjC (.inr (.inr (.inl (.p1, _)))) h
  have h4_caller : μ4.val caller = embC .c1 (.logic .A) := by
    rw [h4out _ (fun u => hDisjC (.inr (.inl (.c4, u))))
      (fun ⟨r, hr⟩ => hDisjC (.inr (.inr (.inl (.p3, r)))) hr) hNotBitC
      (hDisjC (.inr (.inl (.c3, .logic .B)))).symm,
      h3out _ (fun u => hDisjC (.inr (.inl (.c3, u)))) hCal3_not_caller hNotBitC
      (hDisjC (.inr (.inl (.c2, .logic .B)))).symm,
      h2out _ (fun u => hDisjC (.inr (.inl (.c2, u))))
      (fun ⟨r, hr⟩ => hDisjC (.inr (.inr (.inl (.p2, r)))) hr) hNotBitC
      (hDisjC (.inr (.inl (.c1, .logic .B)))).symm, h1cal]
  have h4_c1A : μ4.val (embC .c1 (.logic .A)) = caller := by
    rw [h4out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this) id (fun h => by have := hEmbCoreInj h; cases this),
      h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this),
      h2out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this) id (fun h => by have := hEmbCoreInj h; cases this), h1_c1A]
  have h4_outside : ∀ z, ¬ modRegion emb z → ¬ isBit Φ z → z ≠ caller → μ4.val z = μ.val z := by
    intro z hzR hzB hzc
    rw [h4out z (fun u h => hzR ⟨.inr (.inl (.c4, u)), h⟩) (fun ⟨r, h⟩ => hzR ⟨.inr (.inr (.inl (.p3, r))), h⟩)
          hzB (fun h => hzR ⟨.inr (.inl (.c3, .logic .B)), h.symm⟩),
        h3out z (fun u h => hzR ⟨.inr (.inl (.c3, u)), h⟩)
          (by rintro (((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) | ((rfl | rfl) | (⟨u, rfl⟩ | ⟨r, rfl⟩)))
              · exact hzR ⟨.inl .de, rfl⟩
              · exact hzR ⟨.inl .di, rfl⟩
              · exact hzR ⟨.inr (.inl (.cb, u)), rfl⟩
              · exact hzR ⟨.inr (.inr (.inr b)), rfl⟩
              · exact hzR ⟨.inl .be, rfl⟩
              · exact hzR ⟨.inl .bi, rfl⟩
              · exact hzR ⟨.inr (.inl (.p1, u)), rfl⟩
              · exact hzR ⟨.inr (.inr (.inl (.p1, r))), rfl⟩)
          hzB (fun h => hzR ⟨.inr (.inl (.c2, .logic .B)), h.symm⟩),
        h2out z (fun u h => hzR ⟨.inr (.inl (.c2, u)), h⟩) (fun ⟨r, h⟩ => hzR ⟨.inr (.inr (.inl (.p2, r))), h⟩)
          hzB (fun h => hzR ⟨.inr (.inl (.c1, .logic .B)), h.symm⟩),
        h1out z (fun u h => hzR ⟨.inr (.inl (.c1, u)), h⟩)
          (by rintro (((rfl | rfl) | (⟨u, rfl⟩ | ⟨b, rfl⟩)) | ((rfl | rfl) | (⟨u, rfl⟩ | ⟨r, rfl⟩)))
              · exact hzR ⟨.inl .de, rfl⟩
              · exact hzR ⟨.inl .di, rfl⟩
              · exact hzR ⟨.inr (.inl (.cb, u)), rfl⟩
              · exact hzR ⟨.inr (.inr (.inr b)), rfl⟩
              · exact hzR ⟨.inl .be, rfl⟩
              · exact hzR ⟨.inl .bi, rfl⟩
              · exact hzR ⟨.inr (.inl (.p0, u)), rfl⟩
              · exact hzR ⟨.inr (.inr (.inl (.p0, r))), rfl⟩)
          hzB hzc]
  refine ⟨μ4, hR1.trans (hR2.trans (hR3.trans hR4)), hacc4, h4_caller, h4_c1A, h4_c4B, h4Bits, h4_outside, ?_⟩
  -- Phase 2: T4(c1) → T4(c2) → T4(c3) → T4(c4).
  intro μ5 hacc5 h5_c1A h5_c4B h5_ret h5R
  change μ5.val (embC .c1 (.logic .A)) = embC .c1 (.logic .A) at h5_c1A
  change μ5.val (embC .c4 (.logic .B)) = ret at h5_c4B
  change μ5.val ret = embC .c4 (.logic .B) at h5_ret
  have h5_c1B : μ5.val (embC .c1 (.logic .B)) = embC .c2 (.logic .A) := by
    rw [h5R _ ⟨.inr (.inl (.c1, .logic .B)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this),
      h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this), h2_c1B]
  have h5_c2A : μ5.val (embC .c2 (.logic .A)) = embC .c1 (.logic .B) := by
    rw [h5R _ ⟨.inr (.inl (.c2, .logic .A)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this),
      h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this), h2_c2A]
  have h5_c1_mid : ∀ u, u ≠ .logic .A → u ≠ .logic .B → μ5.val (embC .c1 u) = μ1.val (embC .c1 u) := by
    intro u hA hB
    rw [h5R _ ⟨.inr (.inl (.c1, u)), rfl⟩ (fun h => hA (hEmbCInj .c1 h)) (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this),
      h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => by have := hEmbCoreInj h; cases this),
      h2out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => hB (hEmbCInj .c1 h))]
  rcases hT4_c1 μ5 hacc5 h5_c1A h5_c1B h5_c2A h5_c1_mid with
    ⟨μ6, hR6, hacc6, h6_c2A, h6_c1, h6out⟩
  -- T4(c2)
  have h6_c2B : μ6.val (embC .c2 (.logic .B)) = embC .c3 (.logic .A) := by
    rw [h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c2, .logic .B)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this), h3_c2B]
  have h6_c3A : μ6.val (embC .c3 (.logic .A)) = embC .c2 (.logic .B) := by
    rw [h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c3, .logic .A)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this), h3_c3A]
  have h6_c2_mid : ∀ u, u ≠ .logic .A → u ≠ .logic .B → μ6.val (embC .c2 u) = μ2.val (embC .c2 u) := by
    intro u hA hB
    rw [h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => hA (hEmbCInj .c2 h)),
      h5R _ ⟨.inr (.inl (.c2, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => by have := hEmbCoreInj h; cases this),
      h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
      (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
      id (fun h => hB (hEmbCInj .c2 h))]
  rcases hT4_c2 μ6 hacc6 h6_c2A h6_c2B h6_c3A h6_c2_mid with
    ⟨μ7, hR7, hacc7, h7_c3A, h7_c2, h7out⟩
  -- T4(c3)
  have h7_c3B : μ7.val (embC .c3 (.logic .B)) = embC .c4 (.logic .A) := by
    rw [h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c3, .logic .B)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this), h4_c3B]
  have h7_c4A : μ7.val (embC .c4 (.logic .A)) = embC .c3 (.logic .B) := by
    rw [h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c4, .logic .A)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this), h4_c4A]
  have h7_c3_mid : ∀ u, u ≠ .logic .A → u ≠ .logic .B → μ7.val (embC .c3 u) = μ3.val (embC .c3 u) := by
    intro u hA hB
    rw [h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => hA (hEmbCInj .c3 h)),
      h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c3, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
      (fun h => by have := hEmbCoreInj h; cases this),
      h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
      id (fun h => hB (hEmbCInj .c3 h))]
  rcases hT4_c3 μ7 hacc7 h7_c3A h7_c3B h7_c4A h7_c3_mid with
    ⟨μ8, hR8, hacc8, h8_c4A, h8_c3, h8out⟩
  -- T4(c4)
  have h8_c4B : μ8.val (embC .c4 (.logic .B)) = ret := by
    rw [h8out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this), h5_c4B]
  have h8_ret : μ8.val ret = embC .c4 (.logic .B) := by
    rw [h8out _ (fun u => hDisjR (.inr (.inl (.c3, u)))) (hDisjR (.inr (.inl (.c4, .logic .A)))).symm,
      h7out _ (fun u => hDisjR (.inr (.inl (.c2, u)))) (hDisjR (.inr (.inl (.c3, .logic .A)))).symm,
      h6out _ (fun u => hDisjR (.inr (.inl (.c1, u)))) (hDisjR (.inr (.inl (.c2, .logic .A)))).symm, h5_ret]
  have h8_c4_mid : ∀ u, u ≠ .logic .A → u ≠ .logic .B → μ8.val (embC .c4 u) = μ4.val (embC .c4 u) := by
    intro u hA hB
    rw [h8out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => hA (hEmbCInj .c4 h)),
      h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h6out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
      h5R _ ⟨.inr (.inl (.c4, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this) (fun h => hB (hEmbCInj .c4 h))]
  rcases hT4_c4 μ8 hacc8 h8_c4A h8_c4B h8_ret h8_c4_mid with
    ⟨μ9, hR9, hacc9, h9_ret, h9_c4, h9out⟩
  refine ⟨μ9, hR6.trans (hR7.trans (hR8.trans hR9)), hacc9, h9_ret, ?_, ?_⟩
  · -- Every vertex in `modRegion emb` is restored to `modInit emb`.
    rintro z ⟨u, rfl⟩
    have h9_t4_out : ∀ w, (∀ x, embC .c1 x ≠ w) → (∀ x, embC .c2 x ≠ w) →
        (∀ x, embC .c3 x ≠ w) → (∀ x, embC .c4 x ≠ w) → w ≠ ret → μ9.val w = μ5.val w := by
      intro w h1 h2 h3 h4 hr
      rw [h9out w h4 hr, h8out w h3 (h4 (.logic .A)).symm,
          h7out w h2 (h3 (.logic .A)).symm, h6out w h1 (h2 (.logic .A)).symm]
    rcases u with ctrl | ⟨idx, u⟩ | ⟨idx, r⟩ | b
    · -- ForallCtrlV (all in R_cal3)
      have hcal3 : R_cal3 (embCtrl ctrl) := by
        cases ctrl
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr rfl))
      change μ9.val (embCtrl ctrl) = modInit emb (embCtrl ctrl)
      rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inl ctrl)),
          h5R _ ⟨.inl ctrl, rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
          (fun h => by have := hEmbCoreInj h; cases this),
          h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
          id (fun h => by have := hEmbCoreInj h; cases this),
          h3_cal3 _ hcal3]
    · -- CallV (7 indices: cb, c1, c2, c3, c4, p0, p1)
      change μ9.val (embC idx u) = modInit emb (embC idx u)
      rw [hModInit_C]
      cases idx with
      | c1 =>
          rw [h9out _ (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.c1, u)))),
              h8out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
              h7out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
              h6_c1 u]
      | c2 =>
          rw [h9out _ (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.c2, u)))),
              h8out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun h => by have := hEmbCoreInj h; cases this),
              h7_c2 u]
      | c3 =>
          rw [h9out _ (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.c3, u)))),
              h8_c3 u]
      | c4 => exact h9_c4 u
      | cb =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.cb, u)))),
              h5R _ ⟨.inr (.inl (.cb, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3_cal3 _ (Or.inl (Or.inr (Or.inl ⟨u, rfl⟩))), hModInit_C]
      | p0 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.p0, u)))),
              h5R _ ⟨.inr (.inl (.p0, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
              id (fun h => by have := hEmbCoreInj h; cases this),
              h2out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h1_cal1 _ (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩))), hModInit_C]
      | p1 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inl (.p1, u)))),
              h5R _ ⟨.inr (.inl (.p1, u)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3_cal3 _ (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩))), hModInit_C]
    · -- Raw4V (p0, p1, p2, p3)
      change μ9.val (embR idx r) = modInit emb (embR idx r)
      rw [hModInit_R]
      cases idx with
      | p0 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inr (.inl (.p0, r))))),
              h5R _ ⟨.inr (.inr (.inl (.p0, r))), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
              id (fun h => by have := hEmbCoreInj h; cases this),
              h2out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h1_cal1 _ (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))), hModInit_R]
      | p1 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inr (.inl (.p1, r))))),
              h5R _ ⟨.inr (.inr (.inl (.p1, r))), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3_cal3 _ (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))), hModInit_R]
      | p2 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inr (.inl (.p2, r))))),
              h5R _ ⟨.inr (.inr (.inl (.p2, r))), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
              id (fun h => by have := hEmbCoreInj h; cases this),
              h3out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (by rintro (((h | h) | (⟨_, h⟩ | ⟨_, h⟩)) | ((h | h) | (⟨_, h⟩ | ⟨_, h⟩))) <;> (have := hEmbCoreInj h; cases this))
              id (fun h => by have := hEmbCoreInj h; cases this),
              h2_p2 _ ⟨r, rfl⟩]
          have hex : ∃ w, embR .p2 w = embR .p2 r := ⟨r, rfl⟩
          rw [dif_pos hex]; rw [hEmbRInj _ hex.choose_spec]
      | p3 =>
          rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this)
              (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inr (.inl (.p3, r))))),
              h5R _ ⟨.inr (.inr (.inl (.p3, r))), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
              (fun h => by have := hEmbCoreInj h; cases this),
              h4_p3 _ ⟨r, rfl⟩]
          have hex : ∃ w, embR .p3 w = embR .p3 r := ⟨r, rfl⟩
          rw [dif_pos hex]; rw [hEmbRInj _ hex.choose_spec]
    · -- body (in R_cal3)
      change μ9.val (embB b) = modInit emb (embB b)
      rw [h9_t4_out _ (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this)
          (fun _ h => by have := hEmbCoreInj h; cases this) (hDisjR (.inr (.inr (.inr b)))),
          h5R _ ⟨.inr (.inr (.inr b)), rfl⟩ (fun h => by have := hEmbCoreInj h; cases this)
          (fun h => by have := hEmbCoreInj h; cases this),
          h4out _ (fun _ h => by have := hEmbCoreInj h; cases this) (fun ⟨_, h⟩ => by have := hEmbCoreInj h; cases this)
          id (fun h => by have := hEmbCoreInj h; cases this),
          h3_cal3 _ (Or.inl (Or.inr (Or.inr ⟨b, rfl⟩)))]
  · -- Outside `modRegion emb ∪ {ret}` unchanged during Phase 2.
    intro z hzR hzr
    rw [h9out z (fun u h => hzR ⟨.inr (.inl (.c4, u)), h⟩) hzr,
        h8out z (fun u h => hzR ⟨.inr (.inl (.c3, u)), h⟩) (fun h => hzR ⟨.inr (.inl (.c4, .logic .A)), h.symm⟩),
        h7out z (fun u h => hzR ⟨.inr (.inl (.c2, u)), h⟩) (fun h => hzR ⟨.inr (.inl (.c3, .logic .A)), h.symm⟩),
        h6out z (fun u h => hzR ⟨.inr (.inl (.c1, u)), h⟩) (fun h => hzR ⟨.inr (.inl (.c2, .logic .A)), h.symm⟩)]
/-- Main structural induction: every compiled sub-module `M` satisfies `TwoPhaseClean` whenever
`LowerModSound M a a'` holds. -/
theorem mod_twoPhaseClean (Φ : QBF) (M : Prog Φ.qprefix.length)
    (hNodup : (progPorts M).Nodup)
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ))
    (hEmbInj : Function.Injective emb)
    (caller ret : LowerCoreV Φ)
    (hNode : ∀ u : LowerModV M,
      (lowerHT Φ).node (.inr (.inl (emb u))) =
        modHTNode (compLowerBitTargets Φ) M (fun x => .inr (.inl (emb x))) caller ret u)
    (hLookup : ∀ v k s f, lowerPortLookup M v k s = some f →
      lowerPortLookup (lowerCompileProg Φ) v k s = some (emb ∘ f))
    (hNotBitC : ¬ isBit Φ caller) (hNotBitR : ¬ isBit Φ ret)
    (hDisjC : ∀ u, (Sum.inr (Sum.inl (emb u)) : LowerCoreV Φ) ≠ caller)
    (hDisjR : ∀ u, (Sum.inr (Sum.inl (emb u)) : LowerCoreV Φ) ≠ ret)
    (a a' : Fin Φ.qprefix.length → Bool)
    (hSound : LowerModSound M a a') :
    TwoPhaseClean Φ (modRegion emb)
      (.inr (.inl (emb (LowerModV.ent M))))
      (.inr (.inl (emb (LowerModV.out M))))
      caller ret (modInit emb) a a' := by
  have hEmbCoreInj : ∀ {M' : Prog Φ.qprefix.length}
      (e : LowerModV M' → LowerModV (lowerCompileProg Φ)),
      Function.Injective e →
      Function.Injective (fun x : LowerModV M' => (Sum.inr (Sum.inl (e x)) : LowerCoreV Φ)) :=
    fun _ hI _ _ h => hI (Sum.inl.inj (Sum.inr.inj h))
  induction M generalizing caller ret a a' with
  | noop =>
      simp only [LowerModSound] at hSound
      subst a'
      have hInjC := hEmbCoreInj emb hEmbInj
      have hpair := pair_twoPhaseClean Φ
        (.inr (.inl (emb NoopV.ent))) (.inr (.inl (emb NoopV.out))) caller ret a
        (fun h => by have := hInjC h; cases this)
        id id hNotBitC
        (Or.inl ⟨by rw [hNode NoopV.ent]; rfl,
          by rw [hNode NoopV.ent]; simp [modHTNode, HTNode.outs, optToList]⟩)
        (Or.inl ⟨by rw [hNode NoopV.out]; rfl,
          by rw [hNode NoopV.out]; simp [modHTNode, HTNode.outs, optToList]⟩)
      refine twoPhaseClean_congr Φ (R2 := modRegion emb) (init2 := modInit emb) ?_ ?_ hpair
      · intro z; constructor
        · rintro (rfl | rfl); exact ⟨NoopV.ent, rfl⟩; exact ⟨NoopV.out, rfl⟩
        · rintro ⟨u, rfl⟩; cases u; exact Or.inl rfl; exact Or.inr rfl
      · intro z hz
        rcases hz with rfl | rfl
        · simp [modInit_apply hEmbInj NoopV.ent, modPartner]
        · have hne : (Sum.inr (Sum.inl (emb NoopV.out)) : LowerCoreV Φ) ≠ .inr (.inl (emb NoopV.ent)) :=
            fun h => by have := hInjC h; cases this
          simp [hne, modInit_apply hEmbInj NoopV.out, modPartner]
  | fail =>
      exact False.elim hSound
  | port v kind slot =>
      have hInjC := hEmbCoreInj emb hEmbInj
      let embC : CallV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inl u)))
      let embRMod : Raw4V → LowerModV (lowerCompileProg Φ) := fun r => emb (.inr r)
      let embR : Raw4V → LowerCoreV Φ := fun r => .inr (.inl (embRMod r))
      have hEmbCInj : Function.Injective embC := fun _ _ h => by
        have := hInjC h; cases this; rfl
      have hEmbRInj : Function.Injective embR := fun _ _ h => by
        have := hInjC h; cases this; rfl
      have hLook : lowerPortLookup (lowerCompileProg Φ) v kind slot = some embRMod :=
        hLookup v kind slot Sum.inr (by simp [lowerPortLookup])
      have hRawTwo : TwoPhase Φ (fun z => ∃ r : Raw4V, embR r = z)
          (embR .ent) (embR .out) (embC (.logic .E)) (embC (.logic .O))
          (fun z => if h : ∃ r : Raw4V, embR r = z then embR (raw4Partner h.choose) else z)
          a a' := by
        cases kind with
        | r0 =>
            rcases hSound with ⟨hav, ha'⟩; subst a'
            exact raw4_twoPhase_read Φ v false slot embRMod hLook
              (embC (.logic .E)) (embC (.logic .O))
              (fun r => hNode (.inr r)) id id
              (fun r h => by have := hInjC h; cases this)
              (fun r h => by have := hInjC h; cases this) a hav
        | r1 =>
            rcases hSound with ⟨hav, ha'⟩; subst a'
            exact raw4_twoPhase_read Φ v true slot embRMod hLook
              (embC (.logic .E)) (embC (.logic .O))
              (fun r => hNode (.inr r)) id id
              (fun r h => by have := hInjC h; cases this)
              (fun r h => by have := hInjC h; cases this) a hav
        | f01 =>
            have hs0 : slot = 0 := by
              rcases port_slot_valid_of_lookup Φ v .f01 slot embRMod hLook with
                ⟨_, h⟩ | ⟨h, _⟩ | ⟨hs, h⟩
              · exact h
              · cases h
              · cases hp : ((lowerBitReads Φ v)[slot]'hs).pol <;> simp [hp] at h
            subst hs0; subst hSound
            exact raw4_twoPhase_f01_any Φ v embRMod hLook
              (embC (.logic .E)) (embC (.logic .O))
              (fun r => hNode (.inr r)) id id
              (fun r h => by have := hInjC h; cases this)
              (fun r h => by have := hInjC h; cases this) a
        | f10 =>
            have hs0 : slot = 0 := by
              rcases port_slot_valid_of_lookup Φ v .f10 slot embRMod hLook with
                ⟨h, _⟩ | ⟨_, h⟩ | ⟨hs, h⟩
              · cases h
              · exact h
              · cases hp : ((lowerBitReads Φ v)[slot]'hs).pol <;> simp [hp] at h
            subst hs0; rcases hSound with ⟨hav, rfl⟩
            exact raw4_twoPhase_f10 Φ v embRMod hLook
              (embC (.logic .E)) (embC (.logic .O))
              (fun r => hNode (.inr r)) id id
              (fun r h => by have := hInjC h; cases this)
              (fun r h => by have := hInjC h; cases this) a hav
      have hCall := call_compose Φ embC hEmbCInj caller (embR .ent) (embR .out) ret
        (fun u => hNode (.inl u))
        (fun z => ∃ r : Raw4V, embR r = z)
        (fun z => if h : ∃ r : Raw4V, embR r = z then embR (raw4Partner h.choose) else z)
        a a' ⟨.ent, rfl⟩ ⟨.out, rfl⟩
        (fun h => by have := hInjC h; cases this)
        (fun _ _ ⟨_, hr⟩ h => by have := hInjC (h.trans hr.symm); cases this)
        (fun _ => id) (fun _ ⟨_, hr⟩ => by rw [← hr]; exact id)
        (fun u => hDisjC (.inl u)) (fun u => hDisjR (.inl u))
        (fun ⟨r, hr⟩ => hDisjC (.inr r) hr) (fun ⟨r, hr⟩ => hDisjR (.inr r) hr)
        hNotBitC hRawTwo
      refine twoPhaseClean_congr Φ (R2 := modRegion emb) (init2 := modInit emb) ?_ ?_ hCall
      · intro z; constructor
        · rintro (⟨u, rfl⟩ | ⟨r, rfl⟩); exact ⟨.inl u, rfl⟩; exact ⟨.inr r, rfl⟩
        · rintro ⟨u | r, rfl⟩; exact Or.inl ⟨u, rfl⟩; exact Or.inr ⟨r, rfl⟩
      · intro z hz
        rcases hz with ⟨u, rfl⟩ | ⟨r, rfl⟩
        · have hex : ∃ w, embC w = embC u := ⟨u, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [hEmbCInj hex.choose_spec]
          exact (modInit_apply hEmbInj (.inl u)).symm
        · have hno : ¬ ∃ w, embC w = embR r := by rintro ⟨w, h⟩; have := hInjC h; cases this
          have hex : ∃ w, embR w = embR r := ⟨r, rfl⟩
          simp only [hno, hex, ↓reduceDIte]
          rw [hEmbRInj hex.choose_spec]
          exact (modInit_apply hEmbInj (.inr r)).symm
  | seq2 m0 m1 ih0 ih1 =>
      rcases hSound with ⟨a1, hS0, hS1⟩
      rcases List.nodup_append.mp hNodup with ⟨hnd0, hnd1, hdisj⟩
      have hInjC := hEmbCoreInj emb hEmbInj
      let embC : CallV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inl u)))
      let emb0Mod : LowerModV m0 → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inl u))
      let emb1Mod : LowerModV m1 → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inr u))
      have hEmbCInj : Function.Injective embC := fun _ _ h => by have := hInjC h; cases this; rfl
      have hEmb0Inj : Function.Injective emb0Mod := fun _ _ h => by have := hEmbInj h; cases this; rfl
      have hEmb1Inj : Function.Injective emb1Mod := fun _ _ h => by have := hEmbInj h; cases this; rfl
      have hLook0 : ∀ v k s f, lowerPortLookup m0 v k s = some f →
          lowerPortLookup (lowerCompileProg Φ) v k s = some (emb0Mod ∘ f) := by
        intro v k s f hf
        exact hLookup v k s (fun r => .inr (.inl (f r))) (by simp [lowerPortLookup, hf])
      have hLook1 : ∀ v k s f, lowerPortLookup m1 v k s = some f →
          lowerPortLookup (lowerCompileProg Φ) v k s = some (emb1Mod ∘ f) := by
        intro v k s f hf
        have hm1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by rw [hf]; rfl)
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr (fun hm0 => hdisj _ hm0 _ hm1 rfl)
        exact hLookup v k s (fun r => .inr (.inr (f r))) (by simp [lowerPortLookup, hnone0, hf])
      have hm0_tp := ih0 hnd0 emb0Mod hEmb0Inj (embC (.logic .E)) (embC (.logic .O))
        (fun u => hNode (.inr (.inl u))) hLook0 id id
        (fun u h => by have := hInjC h; cases this)
        (fun u h => by have := hInjC h; cases this) a a1 hS0
      have hm1_tp := ih1 hnd1 emb1Mod hEmb1Inj (embC (.logic .B)) ret
        (fun u => hNode (.inr (.inr u))) hLook1 id hNotBitR
        (fun u h => by have := hInjC h; cases this)
        (fun u => hDisjR (.inr (.inr u))) a1 a' hS1
      have hCall0 := call_compose Φ embC hEmbCInj caller
        (.inr (.inl (emb0Mod (LowerModV.ent m0))))
        (.inr (.inl (emb0Mod (LowerModV.out m0))))
        (.inr (.inl (emb1Mod (LowerModV.ent m1))))
        (fun u => hNode (.inl u)) (modRegion emb0Mod) (modInit emb0Mod) a a1
        ⟨LowerModV.ent m0, rfl⟩ ⟨LowerModV.out m0, rfl⟩
        (fun h => LowerModV.ent_ne_out m0 (hEmb0Inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ _ ⟨_, hb⟩ h => by have := hInjC (h.trans hb.symm); cases this)
        (fun _ => id) (fun _ ⟨_, hb⟩ => by rw [← hb]; exact id)
        (fun u => hDisjC (.inl u)) (fun _ h => by have := hInjC h; cases this)
        (fun ⟨u, hu⟩ => hDisjC (.inr (.inl u)) hu)
        (fun ⟨_, h⟩ => by have := hInjC h; cases this)
        hNotBitC (TwoPhaseClean.toTwoPhase Φ (by rintro _ ⟨_, rfl⟩; exact id) id hm0_tp)
      have hSeq := seq_clean_compose Φ _ (modRegion emb1Mod)
        (embC (.logic .A)) (embC (.logic .B))
        (.inr (.inl (emb1Mod (LowerModV.ent m1))))
        (.inr (.inl (emb1Mod (LowerModV.out m1))))
        caller ret _ (modInit emb1Mod) a a1 a'
        (Or.inl ⟨.logic .A, rfl⟩) (Or.inl ⟨.logic .B, rfl⟩)
        ⟨LowerModV.ent m1, rfl⟩ ⟨LowerModV.out m1, rfl⟩
        (by rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) ⟨_, h⟩ <;> (have := hInjC h; cases this))
        (fun _ h => by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id)
        (by rintro _ ⟨_, rfl⟩; exact id)
        (fun h => by rcases h with ⟨u, hu⟩ | ⟨u, hu⟩; exact hDisjC (.inl u) hu; exact hDisjC (.inr (.inl u)) hu)
        (fun ⟨u, hu⟩ => hDisjC (.inr (.inr u)) hu) hNotBitC
        (fun h => by rcases h with ⟨u, hu⟩ | ⟨u, hu⟩; exact hDisjR (.inl u) hu; exact hDisjR (.inr (.inl u)) hu)
        (fun ⟨u, hu⟩ => hDisjR (.inr (.inr u)) hu)
        hCall0 hm1_tp
      refine twoPhaseClean_congr Φ (R2 := modRegion emb) (init2 := modInit emb) ?_ ?_ hSeq
      · intro z; constructor
        · rintro ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
          · exact ⟨.inl u, rfl⟩
          · exact ⟨.inr (.inl u), rfl⟩
          · exact ⟨.inr (.inr u), rfl⟩
        · rintro ⟨u | u | u, rfl⟩
          · exact Or.inl (Or.inl ⟨u, rfl⟩)
          · exact Or.inl (Or.inr ⟨u, rfl⟩)
          · exact Or.inr ⟨u, rfl⟩
      · intro z hz
        rcases hz with (⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩
        · have hex : ∃ w, embC w = embC u := ⟨u, rfl⟩
          simp only [hex, true_or, ↓reduceIte, ↓reduceDIte]
          rw [hEmbCInj hex.choose_spec]
          exact (modInit_apply hEmbInj (.inl u)).symm
        · have hno : ¬ ∃ w, embC w = .inr (.inl (emb0Mod u)) := by
            rintro ⟨w, h⟩; have := hInjC h; cases this
          have hmem : modRegion emb0Mod (.inr (.inl (emb0Mod u))) := ⟨u, rfl⟩
          simp only [hno, hmem, or_true, ↓reduceIte, ↓reduceDIte]
          exact (modInit_apply hEmb0Inj u).trans (modInit_apply hEmbInj (.inr (.inl u))).symm
        · have hno1 : ¬ ((∃ w, embC w = .inr (.inl (emb1Mod u))) ∨ modRegion emb0Mod (.inr (.inl (emb1Mod u)))) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> (have := hInjC h; cases this)
          simp only [hno1, ↓reduceIte]
          exact (modInit_apply hEmb1Inj u).trans (modInit_apply hEmbInj (.inr (.inr u))).symm
  | choice m0 m1 ih0 ih1 =>
      rcases List.nodup_append.mp hNodup with ⟨hnd0, hnd1, hdisj⟩
      have hInjC := hEmbCoreInj emb hEmbInj
      let embCh : ChoiceV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inl u)))
      let emb0Mod : LowerModV m0 → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inl u))
      let emb1Mod : LowerModV m1 → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inr u))
      have hEmb0Inj : Function.Injective emb0Mod := fun _ _ h => by have := hEmbInj h; cases this; rfl
      have hEmb1Inj : Function.Injective emb1Mod := fun _ _ h => by have := hEmbInj h; cases this; rfl
      have hLook0 : ∀ v k s f, lowerPortLookup m0 v k s = some f →
          lowerPortLookup (lowerCompileProg Φ) v k s = some (emb0Mod ∘ f) := by
        intro v k s f hf
        exact hLookup v k s (fun r => .inr (.inl (f r))) (by simp [lowerPortLookup, hf])
      have hLook1 : ∀ v k s f, lowerPortLookup m1 v k s = some f →
          lowerPortLookup (lowerCompileProg Φ) v k s = some (emb1Mod ∘ f) := by
        intro v k s f hf
        have hm1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by rw [hf]; rfl)
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr (fun hm0 => hdisj _ hm0 _ hm1 rfl)
        exact hLookup v k s (fun r => .inr (.inr (f r))) (by simp [lowerPortLookup, hnone0, hf])
      rcases hSound with hS0 | hS1
      · -- Left branch (m0)
        have hEntPair := pair_twoPhaseClean Φ (embCh .ent) (embCh .inp) caller
          (.inr (.inl (emb0Mod (LowerModV.ent m0)))) a
          (fun h => by have := hInjC h; cases this)
          id id hNotBitC
          (Or.inl ⟨by rw [hNode (.inl .ent)]; rfl,
            by rw [hNode (.inl .ent)]; simp [modHTNode, HTNode.outs, optToList, embCh]⟩)
          (Or.inl ⟨by rw [hNode (.inl .inp)]; rfl,
            by rw [hNode (.inl .inp)]; simp [modHTNode, HTNode.outs, optToList, emb0Mod]⟩)
        have hm0_tp := ih0 hnd0 emb0Mod hEmb0Inj (embCh .inp) (embCh .out)
          (fun u => hNode (.inr (.inl u))) hLook0 id id
          (fun u h => by have := hInjC h; cases this)
          (fun u h => by have := hInjC h; cases this) a a' hS0
        have hOutPair := pair_twoPhaseClean Φ (embCh .out) (embCh .m)
          (.inr (.inl (emb0Mod (LowerModV.out m0)))) ret a'
          (fun h => by have := hInjC h; cases this)
          id id id
          (Or.inl ⟨by rw [hNode (.inl .out)]; rfl,
            by rw [hNode (.inl .out)]; simp [modHTNode, HTNode.outs, optToList, embCh]⟩)
          (Or.inl ⟨by rw [hNode (.inl .m)]; rfl,
            by rw [hNode (.inl .m)]; simp [modHTNode, HTNode.outs, optToList]⟩)
        have hLeft := seq_clean_compose Φ _ (modRegion emb0Mod)
          (embCh .ent) (embCh .inp)
          (.inr (.inl (emb0Mod (LowerModV.ent m0)))) (.inr (.inl (emb0Mod (LowerModV.out m0))))
          caller (embCh .out) _ (modInit emb0Mod) a a a'
          (Or.inl rfl) (Or.inr rfl) ⟨LowerModV.ent m0, rfl⟩ ⟨LowerModV.out m0, rfl⟩
          (by rintro x (rfl | rfl) ⟨_, h⟩ <;> (have := hInjC h; cases this))
          (fun _ h => by rcases h with rfl | rfl <;> exact id) (by rintro _ ⟨_, rfl⟩; exact id)
          (fun h => by rcases h with h | h; exact hDisjC (.inl .ent) h.symm; exact hDisjC (.inl .inp) h.symm)
          (fun ⟨u, hu⟩ => hDisjC (.inr (.inl u)) hu) hNotBitC
          (fun h => by rcases h with h | h <;> (have := hInjC h; cases this))
          (fun ⟨_, h⟩ => by have := hInjC h; cases this)
          hEntPair hm0_tp
        have hBranch := seq_clean_compose Φ _ _
          (embCh .ent) (.inr (.inl (emb0Mod (LowerModV.out m0)))) (embCh .out) (embCh .m)
          caller ret _ _ a a' a'
          (Or.inl (Or.inl rfl)) (Or.inr ⟨LowerModV.out m0, rfl⟩) (Or.inl rfl) (Or.inr rfl)
          (by rintro x ((rfl | rfl) | ⟨_, rfl⟩) (h | h) <;> (have := hInjC h; cases this))
          (fun _ h => by rcases h with (rfl | rfl) | ⟨_, rfl⟩ <;> exact id)
          (fun _ h => by rcases h with rfl | rfl <;> exact id)
          (fun h => by rcases h with (h | h) | ⟨u, hu⟩
                       · exact hDisjC (.inl .ent) h.symm
                       · exact hDisjC (.inl .inp) h.symm
                       · exact hDisjC (.inr (.inl u)) hu)
          (fun h => by rcases h with h | h; exact hDisjC (.inl .out) h.symm; exact hDisjC (.inl .m) h.symm)
          hNotBitC
          (fun h => by rcases h with (h | h) | ⟨u, hu⟩
                       · exact hDisjR (.inl .ent) h.symm
                       · exact hDisjR (.inl .inp) h.symm
                       · exact hDisjR (.inr (.inl u)) hu)
          (fun h => by rcases h with h | h; exact hDisjR (.inl .out) h.symm; exact hDisjR (.inl .m) h.symm)
          hLeft hOutPair
        have hWide := twoPhaseClean_widen Φ _ (modRegion emb1Mod)
          (embCh .ent) (embCh .m) caller ret _ (modInit emb1Mod) a a'
          (by rintro x (((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) ⟨_, h⟩ <;> (have := hInjC h; cases this))
          (Or.inl (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
          (by rintro _ ⟨_, rfl⟩; exact id)
          (fun ⟨u, hu⟩ => hDisjC (.inr (.inr u)) hu) (fun ⟨u, hu⟩ => hDisjR (.inr (.inr u)) hu)
          hBranch
        refine twoPhaseClean_congr Φ (R2 := modRegion emb) (init2 := modInit emb) ?_ ?_ hWide
        · intro z; constructor
          · rintro ((((rfl | rfl) | ⟨u, rfl⟩) | (rfl | rfl)) | ⟨u, rfl⟩)
            · exact ⟨.inl .ent, rfl⟩
            · exact ⟨.inl .inp, rfl⟩
            · exact ⟨.inr (.inl u), rfl⟩
            · exact ⟨.inl .out, rfl⟩
            · exact ⟨.inl .m, rfl⟩
            · exact ⟨.inr (.inr u), rfl⟩
          · rintro ⟨c | u | u, rfl⟩
            · cases c
              · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl (Or.inr ⟨u, rfl⟩))
            · exact Or.inr ⟨u, rfl⟩
        · intro z hz
          rcases hz with (((rfl | rfl) | ⟨u, rfl⟩) | (rfl | rfl)) | ⟨u, rfl⟩
          · simp only [true_or, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .ent)).symm
          · have hne : embCh .inp ≠ embCh .ent := fun h => by have := hInjC h; cases this
            simp only [or_true, true_or, hne, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .inp)).symm
          · have hno : ¬ (Sum.inr (Sum.inl (emb0Mod u)) = embCh .ent ∨
                Sum.inr (Sum.inl (emb0Mod u)) = embCh .inp) := by
              rintro (h | h) <;> (have := hInjC h; cases this)
            have hm : modRegion emb0Mod (.inr (.inl (emb0Mod u))) := ⟨u, rfl⟩
            simp only [hno, hm, or_true, true_or, ↓reduceIte]
            exact (modInit_apply hEmb0Inj u).trans (modInit_apply hEmbInj (.inr (.inl u))).symm
          · have hno : ¬ ((embCh .out = embCh .ent ∨ embCh .out = embCh .inp) ∨
                modRegion emb0Mod (embCh .out)) := by
              rintro ((h | h) | ⟨_, h⟩) <;> (have := hInjC h; cases this)
            simp only [hno, true_or, or_true, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .out)).symm
          · have hno : ¬ ((embCh .m = embCh .ent ∨ embCh .m = embCh .inp) ∨
                modRegion emb0Mod (embCh .m)) := by
              rintro ((h | h) | ⟨_, h⟩) <;> (have := hInjC h; cases this)
            have hne : embCh .m ≠ embCh .out := fun h => by have := hInjC h; cases this
            simp only [hno, hne, or_true, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .m)).symm
          · have hno : ¬ (((Sum.inr (Sum.inl (emb1Mod u)) = embCh .ent ∨
                Sum.inr (Sum.inl (emb1Mod u)) = embCh .inp) ∨
                modRegion emb0Mod (.inr (.inl (emb1Mod u)))) ∨
                (Sum.inr (Sum.inl (emb1Mod u)) = embCh .out ∨
                Sum.inr (Sum.inl (emb1Mod u)) = embCh .m)) := by
              rintro (((h | h) | ⟨_, h⟩) | (h | h)) <;> (have := hInjC h; cases this)
            simp only [hno, ↓reduceIte]
            exact (modInit_apply hEmb1Inj u).trans (modInit_apply hEmbInj (.inr (.inr u))).symm
      · -- Right branch (m1)
        have hEntPair := pair_twoPhaseClean Φ (embCh .ent) (embCh .inp) caller
          (.inr (.inl (emb1Mod (LowerModV.ent m1)))) a
          (fun h => by have := hInjC h; cases this)
          id id hNotBitC
          (Or.inl ⟨by rw [hNode (.inl .ent)]; rfl,
            by rw [hNode (.inl .ent)]; simp [modHTNode, HTNode.outs, optToList, embCh]⟩)
          (Or.inl ⟨by rw [hNode (.inl .inp)]; rfl,
            by rw [hNode (.inl .inp)]; simp [modHTNode, HTNode.outs, optToList, emb1Mod]⟩)
        have hm1_tp := ih1 hnd1 emb1Mod hEmb1Inj (embCh .inp) (embCh .out)
          (fun u => hNode (.inr (.inr u))) hLook1 id id
          (fun u h => by have := hInjC h; cases this)
          (fun u h => by have := hInjC h; cases this) a a' hS1
        have hOutPair := pair_twoPhaseClean Φ (embCh .out) (embCh .m)
          (.inr (.inl (emb1Mod (LowerModV.out m1)))) ret a'
          (fun h => by have := hInjC h; cases this)
          id id id
          (Or.inr ⟨by rw [hNode (.inl .out)]; rfl, by rw [hNode (.inl .out)]; rfl⟩)
          (Or.inl ⟨by rw [hNode (.inl .m)]; rfl,
            by rw [hNode (.inl .m)]; simp [modHTNode, HTNode.outs, optToList]⟩)
        have hLeft := seq_clean_compose Φ _ (modRegion emb1Mod)
          (embCh .ent) (embCh .inp)
          (.inr (.inl (emb1Mod (LowerModV.ent m1)))) (.inr (.inl (emb1Mod (LowerModV.out m1))))
          caller (embCh .out) _ (modInit emb1Mod) a a a'
          (Or.inl rfl) (Or.inr rfl) ⟨LowerModV.ent m1, rfl⟩ ⟨LowerModV.out m1, rfl⟩
          (by rintro x (rfl | rfl) ⟨_, h⟩ <;> (have := hInjC h; cases this))
          (fun _ h => by rcases h with rfl | rfl <;> exact id) (by rintro _ ⟨_, rfl⟩; exact id)
          (fun h => by rcases h with h | h; exact hDisjC (.inl .ent) h.symm; exact hDisjC (.inl .inp) h.symm)
          (fun ⟨u, hu⟩ => hDisjC (.inr (.inr u)) hu) hNotBitC
          (fun h => by rcases h with h | h <;> (have := hInjC h; cases this))
          (fun ⟨_, h⟩ => by have := hInjC h; cases this)
          hEntPair hm1_tp
        have hBranch := seq_clean_compose Φ _ _
          (embCh .ent) (.inr (.inl (emb1Mod (LowerModV.out m1)))) (embCh .out) (embCh .m)
          caller ret _ _ a a' a'
          (Or.inl (Or.inl rfl)) (Or.inr ⟨LowerModV.out m1, rfl⟩) (Or.inl rfl) (Or.inr rfl)
          (by rintro x ((rfl | rfl) | ⟨_, rfl⟩) (h | h) <;> (have := hInjC h; cases this))
          (fun _ h => by rcases h with (rfl | rfl) | ⟨_, rfl⟩ <;> exact id)
          (fun _ h => by rcases h with rfl | rfl <;> exact id)
          (fun h => by rcases h with (h | h) | ⟨u, hu⟩
                       · exact hDisjC (.inl .ent) h.symm
                       · exact hDisjC (.inl .inp) h.symm
                       · exact hDisjC (.inr (.inr u)) hu)
          (fun h => by rcases h with h | h; exact hDisjC (.inl .out) h.symm; exact hDisjC (.inl .m) h.symm)
          hNotBitC
          (fun h => by rcases h with (h | h) | ⟨u, hu⟩
                       · exact hDisjR (.inl .ent) h.symm
                       · exact hDisjR (.inl .inp) h.symm
                       · exact hDisjR (.inr (.inr u)) hu)
          (fun h => by rcases h with h | h; exact hDisjR (.inl .out) h.symm; exact hDisjR (.inl .m) h.symm)
          hLeft hOutPair
        have hWide := twoPhaseClean_widen Φ _ (modRegion emb0Mod)
          (embCh .ent) (embCh .m) caller ret _ (modInit emb0Mod) a a'
          (by rintro x (((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) ⟨_, h⟩ <;> (have := hInjC h; cases this))
          (Or.inl (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
          (by rintro _ ⟨_, rfl⟩; exact id)
          (fun ⟨u, hu⟩ => hDisjC (.inr (.inl u)) hu) (fun ⟨u, hu⟩ => hDisjR (.inr (.inl u)) hu)
          hBranch
        refine twoPhaseClean_congr Φ (R2 := modRegion emb) (init2 := modInit emb) ?_ ?_ hWide
        · intro z; constructor
          · rintro ((((rfl | rfl) | ⟨u, rfl⟩) | (rfl | rfl)) | ⟨u, rfl⟩)
            · exact ⟨.inl .ent, rfl⟩
            · exact ⟨.inl .inp, rfl⟩
            · exact ⟨.inr (.inr u), rfl⟩
            · exact ⟨.inl .out, rfl⟩
            · exact ⟨.inl .m, rfl⟩
            · exact ⟨.inr (.inl u), rfl⟩
          · rintro ⟨c | u | u, rfl⟩
            · cases c
              · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr ⟨u, rfl⟩
            · exact Or.inl (Or.inl (Or.inr ⟨u, rfl⟩))
        · intro z hz
          rcases hz with (((rfl | rfl) | ⟨u, rfl⟩) | (rfl | rfl)) | ⟨u, rfl⟩
          · simp only [true_or, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .ent)).symm
          · have hne : embCh .inp ≠ embCh .ent := fun h => by have := hInjC h; cases this
            simp only [or_true, true_or, hne, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .inp)).symm
          · have hno : ¬ (Sum.inr (Sum.inl (emb1Mod u)) = embCh .ent ∨
                Sum.inr (Sum.inl (emb1Mod u)) = embCh .inp) := by
              rintro (h | h) <;> (have := hInjC h; cases this)
            have hm : modRegion emb1Mod (.inr (.inl (emb1Mod u))) := ⟨u, rfl⟩
            simp only [hno, hm, or_true, true_or, ↓reduceIte]
            exact (modInit_apply hEmb1Inj u).trans (modInit_apply hEmbInj (.inr (.inr u))).symm
          · have hno : ¬ ((embCh .out = embCh .ent ∨ embCh .out = embCh .inp) ∨
                modRegion emb1Mod (embCh .out)) := by
              rintro ((h | h) | ⟨_, h⟩) <;> (have := hInjC h; cases this)
            simp only [hno, true_or, or_true, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .out)).symm
          · have hno : ¬ ((embCh .m = embCh .ent ∨ embCh .m = embCh .inp) ∨
                modRegion emb1Mod (embCh .m)) := by
              rintro ((h | h) | ⟨_, h⟩) <;> (have := hInjC h; cases this)
            have hne : embCh .m ≠ embCh .out := fun h => by have := hInjC h; cases this
            simp only [hno, hne, or_true, ↓reduceIte]; exact (modInit_apply hEmbInj (.inl .m)).symm
          · have hno : ¬ (((Sum.inr (Sum.inl (emb0Mod u)) = embCh .ent ∨
                Sum.inr (Sum.inl (emb0Mod u)) = embCh .inp) ∨
                modRegion emb1Mod (.inr (.inl (emb0Mod u)))) ∨
                (Sum.inr (Sum.inl (emb0Mod u)) = embCh .out ∨
                Sum.inr (Sum.inl (emb0Mod u)) = embCh .m)) := by
              rintro (((h | h) | ⟨_, h⟩) | (h | h)) <;> (have := hInjC h; cases this)
            simp only [hno, ↓reduceIte]
            exact (modInit_apply hEmb0Inj u).trans (modInit_apply hEmbInj (.inr (.inl u))).symm
  | forallVar v s0 s1 body ih =>
      rcases hSound with ⟨a1, a3, hS1, ha1, hS2, ha3, rfl⟩
      rcases List.nodup_append.mp hNodup with ⟨_, hndB, hdisj⟩
      have hInjC := hEmbCoreInj emb hEmbInj
      let embBMod : LowerModV body → LowerModV (lowerCompileProg Φ) := fun u => emb (.inr (.inr (.inr u)))
      have hEmbBInj : Function.Injective embBMod := fun _ _ h => by have := hEmbInj h; cases this; rfl
      have hLookB : ∀ w k s f, lowerPortLookup body w k s = some f →
          lowerPortLookup (lowerCompileProg Φ) w k s = some (embBMod ∘ f) := by
        intro w k s f hf
        have hmB : (w, k, s) ∈ progPorts body :=
          (lowerPortLookup_isSome_iff body w k s).mp (by rw [hf]; rfl)
        have hne0 : ¬ (v = w ∧ k = .r0 ∧ s = s0) := by
          rintro ⟨hv, hk, hs⟩; exact hdisj (v, .r0, s0) (by simp) (w, k, s) hmB (by simp [hv, hk, hs])
        have hne1 : ¬ (v = w ∧ k = .r1 ∧ s = s1) := by
          rintro ⟨hv, hk, hs⟩; exact hdisj (v, .r1, s1) (by simp) (w, k, s) hmB (by simp [hv, hk, hs])
        have hne2 : ¬ (v = w ∧ k = .f01 ∧ s = 0) := by
          rintro ⟨hv, hk, hs⟩; exact hdisj (v, .f01, 0) (by simp) (w, k, s) hmB (by simp [hv, hk, hs])
        have hne3 : ¬ (v = w ∧ k = .f10 ∧ s = 0) := by
          rintro ⟨hv, hk, hs⟩; exact hdisj (v, .f10, 0) (by simp) (w, k, s) hmB (by simp [hv, hk, hs])
        exact hLookup w k s (fun r => .inr (.inr (.inr (f r))))
          (by simp [lowerPortLookup, hne0, hne1, hne2, hne3, hf])
      have hP0 : lowerPortLookup (lowerCompileProg Φ) v .r0 s0 =
          some (fun r => emb (.inr (.inr (.inl (.p0, r))))) :=
        hLookup v .r0 s0 _ (by simp [lowerPortLookup])
      have hP1 : lowerPortLookup (lowerCompileProg Φ) v .r1 s1 =
          some (fun r => emb (.inr (.inr (.inl (.p1, r))))) :=
        hLookup v .r1 s1 _ (by simp [lowerPortLookup])
      have hP2 : lowerPortLookup (lowerCompileProg Φ) v .f01 0 =
          some (fun r => emb (.inr (.inr (.inl (.p2, r))))) :=
        hLookup v .f01 0 _ (by simp [lowerPortLookup])
      have hP3 : lowerPortLookup (lowerCompileProg Φ) v .f10 0 =
          some (fun r => emb (.inr (.inr (.inl (.p3, r))))) :=
        hLookup v .f10 0 _ (by simp [lowerPortLookup])
      have hBody1 := ih hndB embBMod hEmbBInj
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O))))))
        (fun u => hNode (.inr (.inr (.inr u)))) hLookB id id
        (fun u h => by have := hInjC h; cases this)
        (fun u h => by have := hInjC h; cases this) a a1 hS1
      have hBody2 := ih hndB embBMod hEmbBInj
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O))))))
        (fun u => hNode (.inr (.inr (.inr u)))) hLookB id id
        (fun u h => by have := hInjC h; cases this)
        (fun u h => by have := hInjC h; cases this) (Function.update a1 v true) a3 hS2
      exact forallVar_twoPhaseClean Φ v s0 s1 body emb hEmbInj caller ret hNode
        hNotBitC hNotBitR hDisjC hDisjR hP0 hP1 hP2 hP3 a a1 a3 ha1 ha3 hBody1 hBody2

/-- Main completeness theorem on the core `HTGraph`: if `Φ.eval = true`, then starting from
`lowerStart Φ` there is a reachable `HTStable` matching in `lowerHT Φ`. -/
theorem lower_completeness (Φ : QBF) (hΦ : Φ.eval = true) :
    ∃ μ' : Matching (LowerCoreV Φ),
      HTReachable (lowerHT Φ) (lowerStart Φ) μ' ∧
      HTStable (lowerHT Φ) μ' := by
  rcases (lowerModSound_compileProg_iff Φ).mpr hΦ with ⟨a', hSound⟩
  have hMod := mod_twoPhaseClean Φ (lowerCompileProg Φ) (progPorts_compileProg_nodup Φ)
    id Function.injective_id (.inl .src) (.inl .fin)
    (fun u => rfl) (fun _ _ _ _ hf => hf) id id
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ => false) a' hSound
  have hacc0 : HTAccept (lowerHT Φ) (lowerStart Φ) := lowerStart_accept Φ
  have hsrc0 : (lowerStart Φ).val (.inl .src) = .inl .src := rfl
  have hmod0 : ∀ x, modRegion (M := lowerCompileProg Φ) id x →
      (lowerStart Φ).val x = modInit (M := lowerCompileProg Φ) id x := by
    rintro x ⟨u, rfl⟩
    rw [modInit_apply Function.injective_id u]; rfl
  have hbits0 : BitsAt Φ (lowerStart Φ) (fun _ => false) := fun _ _ => rfl
  rcases hMod (lowerStart Φ) hacc0 hsrc0 hmod0 hbits0 with
    ⟨μ1, hR1, hacc1, _, _, h1out_single, _, h1outside, _⟩
  have h1fin : μ1.val (.inl .fin) = .inl .fin0 := by
    rw [h1outside (.inl .fin) (fun ⟨_, h⟩ => by cases h) id (fun h => by cases h)]
    rfl
  have hfin_si : ((lowerHT Φ).node (.inl .fin)).si =
      some (.inr (.inl (LowerModV.out (lowerCompileProg Φ)))) := rfl
  have hfin_out : μ1.val (.inl .fin) ∈ ((lowerHT Φ).node (.inl .fin)).outs := by
    rw [h1fin]; simp [lowerHT, htGraphOfOriented, lowerHTNode, HTNode.outs, optToList]
  rcases ht_step_si (lowerHT Φ) hacc1 h1out_single hfin_si hfin_out with
    ⟨μ2, hs2, _, _, h2fin0, _⟩
  rw [h1fin] at h2fin0
  have hacc2 : HTAccept (lowerHT Φ) μ2 := ht_accept_step (lowerHT Φ) hs2
  have hReach2 : HTReachable (lowerHT Φ) (lowerStart Φ) μ2 := hR1.trans (.single hs2)
  have hUniq2 : HTUniqueSingle μ2 :=
    ht_unique_single_reachable (lowerHT Φ) (lowerStart_uniqueSingle Φ) hReach2
  rcases hUniq2 with ⟨s, hs⟩
  have hsEq : s = .inl .fin0 := ((hs (.inl .fin0)).mp h2fin0).symm
  subst hsEq
  exact ⟨μ2, hReach2, ht_stable_of_fin0 Φ hacc2 hs⟩
end Roommates.Convergence.ReachQBFLower
