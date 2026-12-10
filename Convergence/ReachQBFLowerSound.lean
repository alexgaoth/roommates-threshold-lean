import Convergence.ReachQBFLowerSoundBit

namespace Roommates.Convergence.ReachQBFLower

open Roommates.Convergence.ReachQBF

/-! ## Soundness of `lowerHT Φ` (Recursive Module Invariant & Main Theorem)

Proves `lower_soundness`:
`(∃ μ', HTReachable (lowerHT Φ) (lowerStart Φ) μ' ∧ HTStable (lowerHT Φ) μ') → Φ.eval = true`.

Every compiled module `M : Prog Φ.qprefix.length` has four lifecycle predicates:
- `ModIdle` (all internal `CallV` in `.idleClean ∨ .idleDirty`, all `Raw4V` at `Raw4Rest`)
- `ModP1` (active Phase 1 from entry assignment `a`)
- `ModSplit` (Phase 1 finished, `M.ent ↔ caller`, `M.out ↔ ret`, all `CallV` in `idle ∨ liveReturned`)
- `ModP2` (active Phase 2 unwinding back to `ModIdle`; never modifies any bit `v`)
-/

/-! ### Section 1: Module embeddings, port-safety, and lifecycle predicates -/

/-- Bit-target map `(tv, tu)` used in `lowerHTNode`. -/
def lowerBitTargets (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) :
    LowerCoreV Φ × LowerCoreV Φ :=
  let p := lowerPortTargets Φ v k s
  (.inr (.inr ⟨v, p.1⟩), .inr (.inr ⟨v, p.2⟩))

/-- A structural embedding of module `M` into `lowerHT Φ` with external `(caller, ret)`. -/
structure ModEmbedded (Φ : QBF) (M : Prog Φ.qprefix.length)
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) : Prop where
  inj : Function.Injective emb
  nodup : (progPorts M).Nodup
  caller_ne_ret : caller ≠ ret
  disj_ext : ∀ u : LowerModV M, .inr (.inl (emb u)) ≠ caller ∧ .inr (.inl (emb u)) ≠ ret
  node_eq : ∀ u : LowerModV M,
    (lowerHT Φ).node (.inr (.inl (emb u))) =
      modHTNode (lowerBitTargets Φ) M (fun x => .inr (.inl (emb x))) caller ret u
  port_up : ∀ (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) (f : Raw4V → LowerModV M),
    lowerPortLookup M v k s = some f →
    lowerPortLookup (lowerCompileProg Φ) v k s = some (emb ∘ f)
  port_down : ∀ (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ)
    (f : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : LowerModV M),
    lowerPortLookup (lowerCompileProg Φ) v k s = some f →
    emb u = f r →
    ∃ g : Raw4V → LowerModV M, lowerPortLookup M v k s = some g ∧ u = g r

theorem modEmbedded_root (Φ : QBF) :
    ModEmbedded Φ (lowerCompileProg Φ) id (.inl .src) (.inl .fin) where
  inj := fun _ _ h => h
  nodup := progPorts_compileProg_nodup Φ
  caller_ne_ret := by simp
  disj_ext := fun _ => ⟨by simp, by simp⟩
  node_eq := fun _ => rfl
  port_up := fun _ _ _ _ h => h
  port_down := fun _ _ _ f r u hf heq => ⟨f, hf, heq⟩

/-- Helper: if `(progPorts m0 ++ progPorts m1).Nodup`, then a port found in `m1` is not in `m0`. -/
private theorem lookup_none_of_nodup_append {n : ℕ} {m0 m1 : Prog n}
    (hnd : (progPorts m0 ++ progPorts m1).Nodup)
    {v : Fin n} {k : PortKind} {s : ℕ} {f : Raw4V → LowerModV m1}
    (hf : lowerPortLookup m1 v k s = some f) :
    lowerPortLookup m0 v k s = none := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hmem1 : (v, k, s) ∈ progPorts m1 := (lowerPortLookup_isSome_iff m1 v k s).mp (by rw [hf]; rfl)
  cases h0 : lowerPortLookup m0 v k s with
  | none => rfl
  | some g =>
    have hmem0 : (v, k, s) ∈ progPorts m0 := (lowerPortLookup_isSome_iff m0 v k s).mp (by rw [h0]; rfl)
    exact absurd rfl (hdisj _ hmem0 _ hmem1)

theorem modEmbedded_port_call {Φ : QBF} {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ}
    {emb : LowerModV (.port v k s) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.port v k s) emb caller ret) :
    CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (.inl u))))
      caller (.inr (.inl (emb (.inr .ent)))) (.inr (.inl (emb (.inr .out)))) ret := by
  refine ⟨fun u1 u2 heq => Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    fun u => ⟨(h.disj_ext (.inl u)).1,
      fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
      fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
      (h.disj_ext (.inl u)).2⟩,
    (h.disj_ext (.inr .ent)).1.symm, (h.disj_ext (.inr .out)).1.symm, h.caller_ne_ret,
    fun heq => Raw4V.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
    (h.disj_ext (.inr .ent)).2, (h.disj_ext (.inr .out)).2, fun u => h.node_eq (.inl u)⟩

theorem modEmbedded_port_call_disj {Φ : QBF} {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ}
    {emb : LowerModV (.port v k s) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.port v k s) emb caller ret)
    {v' : Fin Φ.qprefix.length} {k' : PortKind} {s' : ℕ}
    {f' : Raw4V → LowerModV (lowerCompileProg Φ)} (r : Raw4V) (u : CallV)
    (hf' : lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f') :
    emb (.inl u) ≠ f' r := by
  intro heq
  rcases h.port_down v' k' s' f' r (.inl u) hf' heq with ⟨g, hg, hgu⟩
  simp only [lowerPortLookup] at hg
  split_ifs at hg
  · cases hg; cases hgu

theorem modEmbedded_port_raw {Φ : QBF} {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ}
    {emb : LowerModV (.port v k s) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.port v k s) emb caller ret) :
    Raw4Embedded Φ v k s (fun r => emb (.inr r)) (emb (.inl (.logic .E))) (emb (.inl (.logic .O))) := by
  refine ⟨?_, fun r => h.node_eq (.inr r)⟩
  have h1 := h.port_up v k s Sum.inr (by simp [lowerPortLookup])
  exact h1

theorem modEmbedded_seq2_call {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.seq2 m0 m1) emb caller ret) :
    CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (.inl u))))
      caller
      (.inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))))
      (.inr (.inl (emb (.inr (.inl (LowerModV.out m0))))))
      (.inr (.inl (emb (.inr (.inr (LowerModV.ent m1)))))) := by
  have hne : LowerModV.ent m0 ≠ LowerModV.out m0 := by
    cases m0 <;> simp [LowerModV.ent, LowerModV.out] <;> intro h <;> cases h
  refine ⟨fun u1 u2 heq => Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    fun u => ⟨(h.disj_ext (.inl u)).1,
      fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
      fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
      fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))⟩,
    (h.disj_ext (.inr (.inl _))).1.symm, (h.disj_ext (.inr (.inl _))).1.symm,
    (h.disj_ext (.inr (.inr _))).1.symm,
    fun heq => hne (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))),
    fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
    fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
    fun u => h.node_eq (.inl u)⟩

theorem modEmbedded_seq2_left {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.seq2 m0 m1) emb caller ret) :
    ModEmbedded Φ m0 (fun u => emb (.inr (.inl u)))
      (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) where
  inj := fun _ _ heq => Sum.inl.inj (Sum.inr.inj (h.inj heq))
  nodup := (List.nodup_append.mp h.nodup).1
  caller_ne_ret := fun heq => CallLogicV.noConfusion (CallV.logic.inj (Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))
  disj_ext := fun u => ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))⟩
  node_eq := fun u => h.node_eq (.inr (.inl u))
  port_up := fun v k s f hf => h.port_up v k s (fun r => .inr (.inl (f r))) (by simp [lowerPortLookup, hf])
  port_down := fun v k s f r u hf heq => by
    rcases h.port_down v k s f r (.inr (.inl u)) hf heq with ⟨g, hg, hgu⟩
    simp only [lowerPortLookup] at hg
    cases h0 : lowerPortLookup m0 v k s with
    | some g0 =>
      rw [h0] at hg; cases hg
      exact ⟨g0, rfl, Sum.inl.inj (Sum.inr.inj hgu)⟩
    | none =>
      rw [h0] at hg
      cases h1 : lowerPortLookup m1 v k s with
      | none => rw [h1] at hg; cases hg
      | some g1 => rw [h1] at hg; cases hg; cases hgu

theorem modEmbedded_seq2_right {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.seq2 m0 m1) emb caller ret) :
    ModEmbedded Φ m1 (fun u => emb (.inr (.inr u)))
      (.inr (.inl (emb (.inl (.logic .B))))) ret where
  inj := fun _ _ heq => Sum.inr.inj (Sum.inr.inj (h.inj heq))
  nodup := (List.nodup_append.mp h.nodup).2.1
  caller_ne_ret := (h.disj_ext (.inl (.logic .B))).2
  disj_ext := fun u => ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    (h.disj_ext (.inr (.inr u))).2⟩
  node_eq := fun u => h.node_eq (.inr (.inr u))
  port_up := fun v k s f hf => by
    have h0 := lookup_none_of_nodup_append h.nodup hf
    exact h.port_up v k s (fun r => .inr (.inr (f r))) (by simp [lowerPortLookup, h0, hf])
  port_down := fun v k s f r u hf heq => by
    rcases h.port_down v k s f r (.inr (.inr u)) hf heq with ⟨g, hg, hgu⟩
    simp only [lowerPortLookup] at hg
    cases h0 : lowerPortLookup m0 v k s with
    | some g0 => rw [h0] at hg; cases hg; cases hgu
    | none =>
      rw [h0] at hg
      cases h1 : lowerPortLookup m1 v k s with
      | none => rw [h1] at hg; cases hg
      | some g1 => rw [h1] at hg; cases hg; exact ⟨g1, rfl, Sum.inr.inj (Sum.inr.inj hgu)⟩

theorem modEmbedded_choice_left {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.choice m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.choice m0 m1) emb caller ret) :
    ModEmbedded Φ m0 (fun u => emb (.inr (.inl u)))
      (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) where
  inj := fun _ _ heq => Sum.inl.inj (Sum.inr.inj (h.inj heq))
  nodup := (List.nodup_append.mp h.nodup).1
  caller_ne_ret := fun heq => ChoiceV.noConfusion (Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))
  disj_ext := fun u => ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))⟩
  node_eq := fun u => h.node_eq (.inr (.inl u))
  port_up := fun v k s f hf => h.port_up v k s (fun r => .inr (.inl (f r))) (by simp [lowerPortLookup, hf])
  port_down := fun v k s f r u hf heq => by
    rcases h.port_down v k s f r (.inr (.inl u)) hf heq with ⟨g, hg, hgu⟩
    simp only [lowerPortLookup] at hg
    cases h0 : lowerPortLookup m0 v k s with
    | some g0 => rw [h0] at hg; cases hg; exact ⟨g0, rfl, Sum.inl.inj (Sum.inr.inj hgu)⟩
    | none =>
      rw [h0] at hg
      cases h1 : lowerPortLookup m1 v k s with
      | none => rw [h1] at hg; cases hg
      | some g1 => rw [h1] at hg; cases hg; cases hgu

theorem modEmbedded_choice_right {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.choice m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.choice m0 m1) emb caller ret) :
    ModEmbedded Φ m1 (fun u => emb (.inr (.inr u)))
      (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) where
  inj := fun _ _ heq => Sum.inr.inj (Sum.inr.inj (h.inj heq))
  nodup := (List.nodup_append.mp h.nodup).2.1
  caller_ne_ret := fun heq => ChoiceV.noConfusion (Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))
  disj_ext := fun u => ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
    fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))⟩
  node_eq := fun u => h.node_eq (.inr (.inr u))
  port_up := fun v k s f hf => by
    have h0 := lookup_none_of_nodup_append h.nodup hf
    exact h.port_up v k s (fun r => .inr (.inr (f r))) (by simp [lowerPortLookup, h0, hf])
  port_down := fun v k s f r u hf heq => by
    rcases h.port_down v k s f r (.inr (.inr u)) hf heq with ⟨g, hg, hgu⟩
    simp only [lowerPortLookup] at hg
    cases h0 : lowerPortLookup m0 v k s with
    | some g0 => rw [h0] at hg; cases hg; cases hgu
    | none =>
      rw [h0] at hg
      cases h1 : lowerPortLookup m1 v k s with
      | none => rw [h1] at hg; cases hg
      | some g1 => rw [h1] at hg; cases hg; exact ⟨g1, rfl, Sum.inr.inj (Sum.inr.inj hgu)⟩

/-- Helper: ports `(caller, mEnt, mOut, ret)` for each of the 7 `CallV`s inside `forallVar`. -/
def forallCallPorts {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) : ForallCallIdx →
    LowerCoreV Φ × LowerCoreV Φ × LowerCoreV Φ × LowerCoreV Φ
  | .cb => (.inr (.inl (emb (.inl .di))),
            .inr (.inl (emb (.inr (.inr (.inr (LowerModV.ent body)))))),
            .inr (.inl (emb (.inr (.inr (.inr (LowerModV.out body)))))),
            .inr (.inl (emb (.inl .be))))
  | .c1 => (caller,
            .inr (.inl (emb (.inl .de))),
            .inr (.inl (emb (.inr (.inl (.p0, .logic .B))))),
            .inr (.inl (emb (.inr (.inl (.c2, .logic .A))))))
  | .c2 => (.inr (.inl (emb (.inr (.inl (.c1, .logic .B))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p2, .ent)))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p2, .out)))))),
            .inr (.inl (emb (.inr (.inl (.c3, .logic .A))))))
  | .c3 => (.inr (.inl (emb (.inr (.inl (.c2, .logic .B))))),
            .inr (.inl (emb (.inl .de))),
            .inr (.inl (emb (.inr (.inl (.p1, .logic .B))))),
            .inr (.inl (emb (.inr (.inl (.c4, .logic .A))))))
  | .c4 => (.inr (.inl (emb (.inr (.inl (.c3, .logic .B))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p3, .ent)))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p3, .out)))))),
            ret)
  | .p0 => (.inr (.inl (emb (.inl .bi))),
            .inr (.inl (emb (.inr (.inr (.inl (.p0, .ent)))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p0, .out)))))),
            .inr (.inl (emb (.inr (.inl (.c1, .logic .O))))))
  | .p1 => (.inr (.inl (emb (.inl .bi))),
            .inr (.inl (emb (.inr (.inr (.inl (.p1, .ent)))))),
            .inr (.inl (emb (.inr (.inr (.inl (.p1, .out)))))),
            .inr (.inl (emb (.inr (.inl (.c3, .logic .O))))))

theorem modEmbedded_forall_call {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret) (idx : ForallCallIdx) :
    let p := forallCallPorts emb caller ret idx
    CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (.inr (.inl (idx, u))))))
      p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hneB : LowerModV.ent body ≠ LowerModV.out body := by
    cases body <;> simp [LowerModV.ent, LowerModV.out] <;> intro h <;> cases h
  cases idx <;>
    refine ⟨fun u1 u2 heq => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).2,
      fun u => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u => h.node_eq (.inr (.inl (_, u)))⟩
  all_goals first
    | exact ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))⟩
    | exact ⟨(h.disj_ext (.inr (.inl _))).1,
        fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1,
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1⟩
    | exact ⟨fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1,
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1⟩
    | exact ⟨fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1,
        fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1,
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1⟩
    | exact ⟨fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1,
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        (h.disj_ext (.inr (.inl _))).2⟩
    | exact ⟨fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
        fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1⟩
    | exact (h.disj_ext _).1.symm
    | exact (h.disj_ext _).2
    | exact fun heq => Sum.noConfusion (h.inj (Sum.inl.inj (Sum.inr.inj heq)))
    | exact fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))
    | exact fun heq => ForallCtrlV.noConfusion (Sum.inl.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))
    | exact fun heq => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).1
    | exact fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))))).2
    | exact fun heq => hneB (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))))

theorem modEmbedded_forall_call_disj {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    {v' : Fin Φ.qprefix.length} {k' : PortKind} {s' : ℕ}
    {f' : Raw4V → LowerModV (lowerCompileProg Φ)} (r : Raw4V) (idx : ForallCallIdx) (u : CallV)
    (hf' : lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f') :
    emb (.inr (.inl (idx, u))) ≠ f' r := by
  intro heq
  rcases h.port_down v' k' s' f' r (.inr (.inl (idx, u))) hf' heq with ⟨g, hg, hgu⟩
  simp only [lowerPortLookup] at hg
  split_ifs at hg <;> try (cases hg; cases hgu)
  cases hb : lowerPortLookup body v' k' s' with
  | none => rw [hb] at hg; cases hg
  | some gb => rw [hb] at hg; cases hg; cases hgu

theorem modEmbedded_forall_body {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret) :
    ModEmbedded Φ body (fun u => emb (.inr (.inr (.inr u))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) where
  inj := fun _ _ heq => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (h.inj heq)))
  nodup := (List.nodup_append.mp h.nodup).2.1
  caller_ne_ret := fun heq => CallLogicV.noConfusion (CallV.logic.inj
    (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))))).2)
  disj_ext := fun u => ⟨fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq)))),
    fun heq => Sum.noConfusion (Sum.inr.inj (h.inj (Sum.inl.inj (Sum.inr.inj heq))))⟩
  node_eq := fun u => h.node_eq (.inr (.inr (.inr u)))
  port_up := fun v' k' s' f hf => by
    have hdisj := (List.nodup_append.mp h.nodup).2.2
    have hmem : (v', k', s') ∈ progPorts body := (lowerPortLookup_isSome_iff body v' k' s').mp (by rw [hf]; rfl)
    have hne0 : ¬ (v = v' ∧ k' = .r0 ∧ s' = s0) := fun ⟨hv, hk, hs⟩ =>
      hdisj (v, .r0, s0) (by simp) (v', k', s') hmem (by subst hv hk hs; rfl)
    have hne1 : ¬ (v = v' ∧ k' = .r1 ∧ s' = s1) := fun ⟨hv, hk, hs⟩ =>
      hdisj (v, .r1, s1) (by simp) (v', k', s') hmem (by subst hv hk hs; rfl)
    have hne2 : ¬ (v = v' ∧ k' = .f01 ∧ s' = 0) := fun ⟨hv, hk, hs⟩ =>
      hdisj (v, .f01, 0) (by simp) (v', k', s') hmem (by subst hv hk hs; rfl)
    have hne3 : ¬ (v = v' ∧ k' = .f10 ∧ s' = 0) := fun ⟨hv, hk, hs⟩ =>
      hdisj (v, .f10, 0) (by simp) (v', k', s') hmem (by subst hv hk hs; rfl)
    exact h.port_up v' k' s' (fun r => .inr (.inr (.inr (f r))))
      (by simp [lowerPortLookup, hne0, hne1, hne2, hne3, hf])
  port_down := fun v' k' s' f r u hf heq => by
    rcases h.port_down v' k' s' f r (.inr (.inr (.inr u))) hf heq with ⟨g, hg, hgu⟩
    simp only [lowerPortLookup] at hg
    split_ifs at hg <;> try (cases hg; cases hgu)
    cases hb : lowerPortLookup body v' k' s' with
    | none => rw [hb] at hg; cases hg
    | some gb => rw [hb] at hg; cases hg; exact ⟨gb, rfl, Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hgu))⟩

theorem modEmbedded_forall_raw {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ}
    (h : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret) :
    Raw4Embedded Φ v .r0 s0 (fun r => emb (.inr (.inr (.inl (.p0, r)))))
      (emb (.inr (.inl (.p0, .logic .E)))) (emb (.inr (.inl (.p0, .logic .O)))) ∧
    Raw4Embedded Φ v .r1 s1 (fun r => emb (.inr (.inr (.inl (.p1, r)))))
      (emb (.inr (.inl (.p1, .logic .E)))) (emb (.inr (.inl (.p1, .logic .O)))) ∧
    Raw4Embedded Φ v .f01 0 (fun r => emb (.inr (.inr (.inl (.p2, r)))))
      (emb (.inr (.inl (.c2, .logic .E)))) (emb (.inr (.inl (.c2, .logic .O)))) ∧
    Raw4Embedded Φ v .f10 0 (fun r => emb (.inr (.inr (.inl (.p3, r)))))
      (emb (.inr (.inl (.c4, .logic .E)))) (emb (.inr (.inl (.c4, .logic .O)))) := by
  refine ⟨⟨h.port_up v .r0 s0 _ (by simp [lowerPortLookup]), fun r => h.node_eq (.inr (.inr (.inl (.p0, r))))⟩,
    ⟨h.port_up v .r1 s1 _ (by simp [lowerPortLookup]), fun r => h.node_eq (.inr (.inr (.inl (.p1, r))))⟩,
    ⟨h.port_up v .f01 0 _ (by simp [lowerPortLookup]), fun r => h.node_eq (.inr (.inr (.inl (.p2, r))))⟩,
    ⟨h.port_up v .f10 0 _ (by simp [lowerPortLookup]), fun r => h.node_eq (.inr (.inr (.inl (.p3, r))))⟩⟩

/-- All bits at rest in assignment `a`. -/
def AllBitsRest (Φ : QBF) (a : Fin Φ.qprefix.length → Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ v : Fin Φ.qprefix.length, BitRest Φ v (a v) μ

/-- All bits except `v0` at rest in assignment `a`. -/
def OtherBitsRest (Φ : QBF) (v0 : Fin Φ.qprefix.length) (a : Fin Φ.qprefix.length → Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ v : Fin Φ.qprefix.length, v ≠ v0 → BitRest Φ v (a v) μ

/-- Every `Raw4V.c` outside module `M` has a `RawCTrapSafe` witness disjoint from `emb (LowerModV M)`. -/
def OuterPortsSafe (Φ : QBF) {M : Prog Φ.qprefix.length}
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ))
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) (c : LowerCoreV Φ),
    lowerPortCore Φ v k s .c = some c →
    (lowerPortLookup M v k s).isNone = true →
    ∃ (embC : CallV → LowerModV (lowerCompileProg Φ))
      (caller ret : LowerCoreV Φ)
      (mEnt mOut cMod : LowerModV (lowerCompileProg Φ)),
      c = .inr (.inl cMod) ∧
      CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
        caller (.inr (.inl mEnt)) (.inr (.inl mOut)) ret ∧
      ((lowerHT Φ).node (.inr (.inl mOut))).outs = [.inr (.inl (embC (.logic .O)))] ∧
      μ.val (.inr (.inl cMod)) = .inr (.inl mOut) ∧
      cMod ≠ mOut ∧
      (∀ u : CallV, cMod ≠ embC u) ∧
      (∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
        (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
        lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → embC u ≠ f' r) ∧
      CallO0Safe (fun u => .inr (.inl (embC u))) μ ∧
      (∀ x : LowerModV M, emb x ≠ cMod ∧ emb x ≠ mOut ∧ ∀ u : CallV, emb x ≠ embC u)

theorem outerPortsSafe_root (Φ : QBF) (μ : Matching (LowerCoreV Φ)) :
    OuterPortsSafe Φ (M := lowerCompileProg Φ) id μ := by
  intro v k s c hpc hnone
  unfold lowerPortCore at hpc
  rw [Option.isNone_iff_eq_none] at hnone
  simp [hnone] at hpc

theorem outerPortsSafe_congr {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : OuterPortsSafe Φ emb μ)
    (heq : ∀ m : LowerModV (lowerCompileProg Φ), (∀ x : LowerModV M, m ≠ emb x) →
      μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m))) :
    OuterPortsSafe Φ emb μ' := by
  intro v k s c hpc hnone
  rcases h v k s c hpc hnone with
    ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, hcm, hne, hcne, hdisj, hsafe, hdisjM⟩
  refine ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, ?_, hne, hcne, hdisj, ?_, hdisjM⟩
  · rw [heq cMod (fun x => (hdisjM x).1.symm)]; exact hcm
  · exact ⟨by change μ'.val (.inr (.inl (embC (.logic .O)))) = _; rw [heq (embC (.logic .O)) (fun x => (hdisjM x).2.2 _ |>.symm)]; exact hsafe.1,
      by change μ'.val (.inr (.inl (embC (.logic .x0)))) ≠ _; rw [heq (embC (.logic .x0)) (fun x => (hdisjM x).2.2 _ |>.symm)]; exact hsafe.2.1,
      by change μ'.val (.inr (.inl (embC (.so .d)))) = _; rw [heq (embC (.so .d)) (fun x => (hdisjM x).2.2 _ |>.symm)]; exact hsafe.2.2.1,
      by change μ'.val (.inr (.inl (embC (.so .b)))) = _; rw [heq (embC (.so .b)) (fun x => (hdisjM x).2.2 _ |>.symm)]; exact hsafe.2.2.2⟩

/-- Quiet/idle state of module `M` (no token inside `M`; all `CallV` in `idleClean ∨ idleDirty`). -/
def ModIdle (Φ : QBF) : (M : Prog Φ.qprefix.length) →
    (LowerModV M → LowerModV (lowerCompileProg Φ)) →
    LowerCoreV Φ → LowerCoreV Φ → Matching (LowerCoreV Φ) → Prop
  | .noop, emb, _, _, μ =>
      μ.val (.inr (.inl (emb NoopV.ent))) = .inr (.inl (emb NoopV.out))
  | .fail, emb, _, _, μ =>
      μ.val (.inr (.inl (emb FailV.ent))) = .inr (.inl (emb FailV.inp)) ∧
      μ.val (.inr (.inl (emb FailV.om))) = .inr (.inl (emb FailV.out)) ∧
      SinkAtRest (fun t => .inr (.inl (emb (FailV.sink t)))) μ
  | .port _ _ _, emb, caller, ret, μ =>
      (∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
          (.inr (.inl (emb (.inr .ent)))) (.inr (.inl (emb (.inr .out)))) ret st μ ∧
        (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
      Raw4Rest (fun r => emb (.inr r)) μ
  | .seq2 m0 m1, emb, caller, ret, μ =>
      (∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
          (.inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))))
          (.inr (.inl (emb (.inr (.inl (LowerModV.out m0))))))
          (.inr (.inl (emb (.inr (.inr (LowerModV.ent m1)))))) st μ ∧
        (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
      ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
        (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) μ ∧
      ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
        (.inr (.inl (emb (.inl (.logic .B))))) ret μ
  | .choice m0 m1, emb, _, _, μ =>
      μ.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) ∧
      μ.val (.inr (.inl (emb (.inl .out)))) = .inr (.inl (emb (.inl .m))) ∧
      ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
      ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ
  | .forallVar _ _ _ body, emb, caller, ret, μ =>
      μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
      μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
      (∀ idx : ForallCallIdx,
        let p := forallCallPorts emb caller ret idx
        ∃ st, CallAt (fun u => .inr (.inl (emb (.inr (.inl (idx, u))))))
            p.1 p.2.1 p.2.2.1 p.2.2.2 st μ ∧
          (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
      (∀ idx : ForallRawIdx, Raw4Rest (fun r => emb (.inr (.inr (.inl (idx, r))))) μ) ∧
      ModIdle Φ body (fun u => emb (.inr (.inr (.inr u))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ

/-- Split state of module `M` after Phase 1 returns (`M.ent ↔ caller`, `M.out ↔ ret`, no token inside `M`). -/
def ModSplit (Φ : QBF) : (M : Prog Φ.qprefix.length) →
    (LowerModV M → LowerModV (lowerCompileProg Φ)) →
    LowerCoreV Φ → LowerCoreV Φ → Matching (LowerCoreV Φ) → Prop
  | .noop, emb, caller, ret, μ =>
      μ.val (.inr (.inl (emb NoopV.ent))) = caller ∧
      μ.val (.inr (.inl (emb NoopV.out))) = ret
  | .fail, _, _, _, _ => False
  | .port _ _ _, emb, caller, ret, μ =>
      (∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
          (.inr (.inl (emb (.inr .ent)))) (.inr (.inl (emb (.inr .out)))) ret st μ ∧
        callPhase st = .liveReturned) ∧
      Raw4Rest (fun r => emb (.inr r)) μ
  | .seq2 m0 m1, emb, caller, ret, μ =>
      (∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
          (.inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))))
          (.inr (.inl (emb (.inr (.inl (LowerModV.out m0))))))
          (.inr (.inl (emb (.inr (.inr (LowerModV.ent m1)))))) st μ ∧
        callPhase st = .liveReturned) ∧
      ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
        (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) μ ∧
      ModSplit Φ m1 (fun u => emb (.inr (.inr u)))
        (.inr (.inl (emb (.inl (.logic .B))))) ret μ
  | .choice m0 m1, emb, caller, ret, μ =>
      μ.val (.inr (.inl (emb (.inl .ent)))) = caller ∧
      μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
      ((ModSplit Φ m0 (fun u => emb (.inr (.inl u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
        ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ) ∨
       (ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
        ModSplit Φ m1 (fun u => emb (.inr (.inr u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ))
  | .forallVar _ _ _ body, emb, caller, ret, μ =>
      μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
      μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
      (∀ idx : ForallCallIdx,
        let p := forallCallPorts emb caller ret idx
        ∃ st, CallAt (fun u => .inr (.inl (emb (.inr (.inl (idx, u))))))
            p.1 p.2.1 p.2.2.1 p.2.2.2 st μ ∧
          match idx with
          | .c1 | .c2 | .c3 | .c4 => callPhase st = .liveReturned
          | .cb | .p0 | .p1 => callPhase st = .idleClean ∨ callPhase st = .idleDirty) ∧
      (∀ idx : ForallRawIdx, Raw4Rest (fun r => emb (.inr (.inr (.inl (idx, r))))) μ) ∧
      ModIdle Φ body (fun u => emb (.inr (.inr (.inr u))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ

/-- Active Phase-2 unwinding state of module `M` (token strictly inside `M`; never modifies bits). -/
def ModP2 (Φ : QBF) : (M : Prog Φ.qprefix.length) →
    (LowerModV M → LowerModV (lowerCompileProg Φ)) →
    LowerCoreV Φ → LowerCoreV Φ → Matching (LowerCoreV Φ) → Prop
  | .noop, emb, _, ret, μ =>
      HTUniqueAt μ (.inr (.inl (emb NoopV.ent))) ∧
      μ.val (.inr (.inl (emb NoopV.out))) = ret
  | .fail, _, _, _, _ => False
  | .port _ _ _, emb, caller, ret, μ =>
      (∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
          (.inr (.inl (emb (.inr .ent)))) (.inr (.inl (emb (.inr .out)))) ret st μ ∧
        callPhase st = .liveUnwind) ∧
      Raw4Rest (fun r => emb (.inr r)) μ
  | .seq2 m0 m1, emb, caller, ret, μ =>
      ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
        (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) μ ∧
      (((∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
            (.inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))))
            (.inr (.inl (emb (.inr (.inl (LowerModV.out m0))))))
            (.inr (.inl (emb (.inr (.inr (LowerModV.ent m1)))))) st μ ∧
          callPhase st = .liveUnwind) ∧
        ModSplit Φ m1 (fun u => emb (.inr (.inr u)))
          (.inr (.inl (emb (.inl (.logic .B))))) ret μ) ∨
       ((∃ st, CallAt (fun u => .inr (.inl (emb (.inl u)))) caller
            (.inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))))
            (.inr (.inl (emb (.inr (.inl (LowerModV.out m0))))))
            (.inr (.inl (emb (.inr (.inr (LowerModV.ent m1)))))) st μ ∧
          (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
        ModP2 Φ m1 (fun u => emb (.inr (.inr u)))
          (.inr (.inl (emb (.inl (.logic .B))))) ret μ))
  | .choice m0 m1, emb, _, ret, μ =>
      μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
      ((HTUniqueAt μ (.inr (.inl (emb (.inl .ent)))) ∧
        ((ModSplit Φ m0 (fun u => emb (.inr (.inl u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
          ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ) ∨
         (ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
          ModSplit Φ m1 (fun u => emb (.inr (.inr u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ))) ∨
       (μ.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) ∧
        ((ModP2 Φ m0 (fun u => emb (.inr (.inl u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
          ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ) ∨
         (ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
          ModP2 Φ m1 (fun u => emb (.inr (.inr u)))
            (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ))) ∨
       (μ.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) ∧
        HTUniqueAt μ (.inr (.inl (emb (.inl .out)))) ∧
        ModIdle Φ m0 (fun u => emb (.inr (.inl u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∧
        ModIdle Φ m1 (fun u => emb (.inr (.inr u)))
          (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ))
  | .forallVar _ _ _ body, emb, caller, ret, μ =>
      μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
      μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
      (∀ idx : ForallRawIdx, Raw4Rest (fun r => emb (.inr (.inr (.inl (idx, r))))) μ) ∧
      ModIdle Φ body (fun u => emb (.inr (.inr (.inr u))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ ∧
      (∀ idx : ForallCallIdx,
        idx = .cb ∨ idx = .p0 ∨ idx = .p1 →
        let p := forallCallPorts emb caller ret idx
        ∃ st, CallAt (fun u => .inr (.inl (emb (.inr (.inl (idx, u))))))
            p.1 p.2.1 p.2.2.1 p.2.2.2 st μ ∧
          (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
      (∃ stage : Fin 4,
        (∀ idx : ForallCallIdx,
          let p := forallCallPorts emb caller ret idx
          let phOK (st : ℕ) : Prop :=
            match idx, stage.val with
            | .c1, 0 => callPhase st = .liveUnwind
            | .c2, 0 | .c3, 0 | .c4, 0 => callPhase st = .liveReturned
            | .c1, 1 => callPhase st = .idleClean ∨ callPhase st = .idleDirty
            | .c2, 1 => callPhase st = .liveUnwind
            | .c3, 1 | .c4, 1 => callPhase st = .liveReturned
            | .c1, 2 | .c2, 2 => callPhase st = .idleClean ∨ callPhase st = .idleDirty
            | .c3, 2 => callPhase st = .liveUnwind
            | .c4, 2 => callPhase st = .liveReturned
            | .c1, 3 | .c2, 3 | .c3, 3 => callPhase st = .idleClean ∨ callPhase st = .idleDirty
            | .c4, 3 => callPhase st = .liveUnwind
            | _, _ => True
          idx = .c1 ∨ idx = .c2 ∨ idx = .c3 ∨ idx = .c4 →
          ∃ st, CallAt (fun u => .inr (.inl (emb (.inr (.inl (idx, u))))))
              p.1 p.2.1 p.2.2.1 p.2.2.2 st μ ∧ phOK st))

theorem modIdle_congr {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (h : ModIdle Φ M emb caller ret μ)
    (heq : ∀ u : LowerModV M, μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u)))) :
    ModIdle Φ M emb caller ret μ' := by
  induction M generalizing caller ret with
  | noop =>
    unfold ModIdle at h ⊢; rw [heq NoopV.ent]; exact h
  | fail =>
    unfold ModIdle at h ⊢
    exact ⟨by rw [heq FailV.ent]; exact h.1, by rw [heq FailV.om]; exact h.2.1,
      ⟨by rw [heq (FailV.sink .d)]; exact h.2.2.1, by rw [heq (FailV.sink .b)]; exact h.2.2.2⟩⟩
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, hr⟩
    have htok : callTok st = none := by
      have hb := callState_phase_basic hc.1
      rcases hph with h1 | h1 <;> rw [h1] at hb <;> exact hb.1
    refine ⟨⟨st, callAt_congr hc htok (fun u => heq (.inl u)), hph⟩,
      ⟨by rw [heq (.inr .ent)]; exact hr.1, by rw [heq (.inr .c)]; exact hr.2.1,
       by rw [heq (.inr (.sr .d))]; exact hr.2.2.1, by rw [heq (.inr (.sr .b))]; exact hr.2.2.2⟩⟩
  | seq2 m0 m1 ih0 ih1 =>
    rcases h with ⟨⟨st, hc, hph⟩, h0, h1⟩
    have htok : callTok st = none := by
      have hb := callState_phase_basic hc.1
      rcases hph with h1' | h1' <;> rw [h1'] at hb <;> exact hb.1
    exact ⟨⟨st, callAt_congr hc htok (fun u => heq (.inl u)), hph⟩,
      ih0 h0 (fun u => heq (.inr (.inl u))), ih1 h1 (fun u => heq (.inr (.inr u)))⟩
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨h1, h2, h0, hm1⟩
    exact ⟨by rw [heq (.inl .ent)]; exact h1, by rw [heq (.inl .out)]; exact h2,
      ih0 h0 (fun u => heq (.inr (.inl u))), ih1 hm1 (fun u => heq (.inr (.inr u)))⟩
  | forallVar v s0 s1 body ih =>
    rcases h with ⟨hde, hbe, hcalls, hraws, hbody⟩
    refine ⟨by rw [heq (.inl .de)]; exact hde, by rw [heq (.inl .be)]; exact hbe, fun idx => ?_, fun idx => ?_,
      ih hbody (fun u => heq (.inr (.inr (.inr u))))⟩
    · rcases hcalls idx with ⟨st, hc, hph⟩
      have htok : callTok st = none := by
        have hb := callState_phase_basic hc.1
        rcases hph with h1 | h1 <;> rw [h1] at hb <;> exact hb.1
      exact ⟨st, callAt_congr hc htok (fun u => heq (.inr (.inl (idx, u)))), hph⟩
    · have hr := hraws idx
      exact ⟨by rw [heq (.inr (.inr (.inl (idx, .ent))))]; exact hr.1,
        by rw [heq (.inr (.inr (.inl (idx, .c))))]; exact hr.2.1,
        by rw [heq (.inr (.inr (.inl (idx, .sr .d))))]; exact hr.2.2.1,
        by rw [heq (.inr (.inr (.inl (idx, .sr .b))))]; exact hr.2.2.2⟩

theorem modSplit_congr {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (h : ModSplit Φ M emb caller ret μ)
    (heq : ∀ u : LowerModV M, μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u)))) :
    ModSplit Φ M emb caller ret μ' := by
  induction M generalizing caller ret with
  | noop =>
    unfold ModSplit at h ⊢
    exact ⟨by rw [heq NoopV.ent]; exact h.1, by rw [heq NoopV.out]; exact h.2⟩
  | fail => exact h
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, hr⟩
    have htok : callTok st = none := by
      have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
    refine ⟨⟨st, callAt_congr hc htok (fun u => heq (.inl u)), hph⟩,
      ⟨by rw [heq (.inr .ent)]; exact hr.1, by rw [heq (.inr .c)]; exact hr.2.1,
       by rw [heq (.inr (.sr .d))]; exact hr.2.2.1, by rw [heq (.inr (.sr .b))]; exact hr.2.2.2⟩⟩
  | seq2 m0 m1 _ ih1 =>
    rcases h with ⟨⟨st, hc, hph⟩, h0, h1⟩
    have htok : callTok st = none := by
      have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
    exact ⟨⟨st, callAt_congr hc htok (fun u => heq (.inl u)), hph⟩,
      modIdle_congr h0 (fun u => heq (.inr (.inl u))), ih1 h1 (fun u => heq (.inr (.inr u)))⟩
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨h1, h2, ⟨hs0, hi1⟩ | ⟨hi0, hs1⟩⟩
    · exact ⟨by rw [heq (.inl .ent)]; exact h1, by rw [heq (.inl .m)]; exact h2,
        Or.inl ⟨ih0 hs0 (fun u => heq (.inr (.inl u))), modIdle_congr hi1 (fun u => heq (.inr (.inr u)))⟩⟩
    · exact ⟨by rw [heq (.inl .ent)]; exact h1, by rw [heq (.inl .m)]; exact h2,
        Or.inr ⟨modIdle_congr hi0 (fun u => heq (.inr (.inl u))), ih1 hs1 (fun u => heq (.inr (.inr u)))⟩⟩
  | forallVar v s0 s1 body _ =>
    rcases h with ⟨hde, hbe, hcalls, hraws, hbody⟩
    refine ⟨by rw [heq (.inl .de)]; exact hde, by rw [heq (.inl .be)]; exact hbe, fun idx => ?_, fun idx => ?_,
      modIdle_congr hbody (fun u => heq (.inr (.inr (.inr u))))⟩
    · rcases hcalls idx with ⟨st, hc, hph⟩
      have htok : callTok st = none := by
        have hb := callState_phase_basic hc.1
        cases idx <;> simp only at hph
        all_goals first
          | (rw [hph] at hb; exact hb.1)
          | (rcases hph with h1 | h1 <;> rw [h1] at hb <;> exact hb.1)
      exact ⟨st, callAt_congr hc htok (fun u => heq (.inr (.inl (idx, u)))), hph⟩
    · have hr := hraws idx
      exact ⟨by rw [heq (.inr (.inr (.inl (idx, .ent))))]; exact hr.1,
        by rw [heq (.inr (.inr (.inl (idx, .c))))]; exact hr.2.1,
        by rw [heq (.inr (.inr (.inl (idx, .sr .d))))]; exact hr.2.2.1,
        by rw [heq (.inr (.inr (.inl (idx, .sr .b))))]; exact hr.2.2.2⟩

theorem modSplit_ent_out {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (h : ModSplit Φ M emb caller ret μ) :
    μ.val (.inr (.inl (emb (LowerModV.ent M)))) = caller ∧
    μ.val (.inr (.inl (emb (LowerModV.out M)))) = ret := by
  induction M generalizing caller ret with
  | noop => exact h
  | fail => exact False.elim h
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, _⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    exact ⟨by change μ.val (.inr (.inl (emb (.inl (.logic .A))))) = caller
              rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl,
      by change μ.val (.inr (.inl (emb (.inl (.logic .B))))) = ret
         rw [hc.2.1 .B, hb.2.2.2.2.2.1]; rfl⟩
  | seq2 m0 m1 _ ih1 =>
    rcases h with ⟨⟨st, hc, hph⟩, _, h1⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    exact ⟨by change μ.val (.inr (.inl (emb (.inl (.logic .A))))) = caller
              rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl, (ih1 h1).2⟩
  | choice m0 m1 _ _ => exact ⟨h.1, h.2.1⟩
  | forallVar v s0 s1 body _ =>
    rcases h with ⟨_, _, hcalls, _, _⟩
    rcases hcalls .c1 with ⟨st1, hc1, hph1⟩
    rcases hcalls .c4 with ⟨st4, hc4, hph4⟩
    have hb1 := callState_phase_basic hc1.1; rw [hph1] at hb1
    have hb4 := callState_phase_basic hc4.1; rw [hph4] at hb4
    exact ⟨by change μ.val (.inr (.inl (emb (.inr (.inl (.c1, .logic .A)))))) = caller
              rw [hc1.2.1 .A, hb1.2.2.2.2.1]; rfl,
      by change μ.val (.inr (.inl (emb (.inr (.inl (.c4, .logic .B)))))) = ret
         rw [hc4.2.1 .B, hb4.2.2.2.2.2.1]; rfl⟩

/-- `RawCTrapSafe` witness localized inside `emb (LowerModV M)`. -/
def PortSafeIn (Φ : QBF) {M : Prog Φ.qprefix.length}
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ))
    (c : LowerCoreV Φ) (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∃ (embC : CallV → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ)
    (mEnt mOut cMod : LowerModV (lowerCompileProg Φ)),
    c = .inr (.inl cMod) ∧
    CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl mEnt)) (.inr (.inl mOut)) ret ∧
    ((lowerHT Φ).node (.inr (.inl mOut))).outs = [.inr (.inl (embC (.logic .O)))] ∧
    μ.val (.inr (.inl cMod)) = .inr (.inl mOut) ∧
    cMod ≠ mOut ∧
    (∀ u : CallV, cMod ≠ embC u) ∧
    (∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
      (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
      lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → embC u ≠ f' r) ∧
    CallO0Safe (fun u => .inr (.inl (embC u))) μ ∧
    (∃ xc, cMod = emb xc) ∧ (∃ xo, mOut = emb xo) ∧ (∀ u : CallV, ∃ xu, embC u = emb xu)

/-- Helper: lift `PortSafeIn` along an injective map `g : LowerModV M0 → LowerModV M`. -/
theorem portSafeIn_map {Φ : QBF} {M0 M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {g : LowerModV M0 → LowerModV M} {c : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (h : PortSafeIn Φ (emb ∘ g) c μ) : PortSafeIn Φ emb c μ := by
  rcases h with ⟨embC, caller, ret, mEnt, mOut, cMod, h1, h2, h3, h4, h5, h6, h7, h8,
    ⟨xc, hxc⟩, ⟨xo, hxo⟩, hxu⟩
  exact ⟨embC, caller, ret, mEnt, mOut, cMod, h1, h2, h3, h4, h5, h6, h7, h8,
    ⟨g xc, hxc⟩, ⟨g xo, hxo⟩, fun u => let ⟨xu, h⟩ := hxu u; ⟨g xu, h⟩⟩

/-- Helper: a `CallV + Raw4V` pair with `CallAt` in `idleClean ∨ idleDirty ∨ liveReturned` and `Raw4Rest` yields `PortSafeIn`. -/
private theorem portSafeIn_of_callRaw {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {embC : CallV → LowerModV M} {embR : Raw4V → LowerModV M}
    {caller ret : LowerCoreV Φ} {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hCemb : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (embC u))))
      caller (.inr (.inl (emb (embR .ent)))) (.inr (.inl (emb (embR .out)))) ret)
    (hRouts : ((lowerHT Φ).node (.inr (.inl (emb (embR .out))))).outs =
      [.inr (.inl (emb (embC (.logic .O))))])
    (hCRne : emb (embR .c) ≠ emb (embR .out))
    (hCne : ∀ u : CallV, emb (embR .c) ≠ emb (embC u))
    (hCdisj : ∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
      (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
      lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → emb (embC u) ≠ f' r)
    (hc : CallAt (fun u => .inr (.inl (emb (embC u))))
      caller (.inr (.inl (emb (embR .ent)))) (.inr (.inl (emb (embR .out)))) ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)
    (hr : Raw4Rest (fun r => emb (embR r)) μ) :
    PortSafeIn Φ emb (.inr (.inl (emb (embR .c)))) μ :=
  ⟨fun u => emb (embC u), caller, ret, emb (embR .ent), emb (embR .out), emb (embR .c),
    rfl, hCemb, hRouts, hr.2.1, hCRne, hCne, hCdisj, callAt_o0Safe hCemb hc hph,
    ⟨embR .c, rfl⟩, ⟨embR .out, rfl⟩, fun u => ⟨embC u, rfl⟩⟩

theorem modIdle_portSafeIn {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModIdle Φ M emb caller ret μ)
    {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ} {f : Raw4V → LowerModV M}
    (hf : lowerPortLookup M v k s = some f) :
    PortSafeIn Φ emb (.inr (.inl (emb (f .c)))) μ := by
  induction M generalizing caller ret with
  | noop => simp [lowerPortLookup] at hf
  | fail => simp [lowerPortLookup] at hf
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with hcond
    cases hf
    rcases h with ⟨⟨st, hc, hph⟩, hr⟩
    refine portSafeIn_of_callRaw (embC := Sum.inl) (embR := Sum.inr)
      (modEmbedded_port_call hemb) ?_
      (fun heq => Raw4V.noConfusion (Sum.inr.inj (hemb.inj heq)))
      (fun u heq => Sum.noConfusion (hemb.inj heq))
      (fun _ _ _ _ r u hf' => modEmbedded_port_call_disj hemb r u hf')
      hc (by rcases hph with h1 | h1; exact Or.inl h1; exact Or.inr (Or.inl h1)) hr
    rw [hemb.node_eq (.inr .out)]; rfl
  | seq2 m0 m1 ih0 ih1 =>
    rcases h with ⟨_, h0, h1⟩
    simp only [lowerPortLookup] at hf
    cases hl0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [hl0] at hf; cases hf
      exact portSafeIn_map (g := fun x => Sum.inr (Sum.inl x)) (ih0 (modEmbedded_seq2_left hemb) h0 hl0)
    | none =>
      rw [hl0] at hf
      cases hl1 : lowerPortLookup m1 v k s with
      | none => rw [hl1] at hf; cases hf
      | some f1 =>
        rw [hl1] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr x)) (ih1 (modEmbedded_seq2_right hemb) h1 hl1)
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨_, _, h0, h1⟩
    simp only [lowerPortLookup] at hf
    cases hl0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [hl0] at hf; cases hf
      exact portSafeIn_map (g := fun x => Sum.inr (Sum.inl x)) (ih0 (modEmbedded_choice_left hemb) h0 hl0)
    | none =>
      rw [hl0] at hf
      cases hl1 : lowerPortLookup m1 v k s with
      | none => rw [hl1] at hf; cases hf
      | some f1 =>
        rw [hl1] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr x)) (ih1 (modEmbedded_choice_right hemb) h1 hl1)
  | forallVar v' s0 s1 body ih =>
    rcases h with ⟨_, _, hcalls, hraws, hbody⟩
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h0 h1 h2 h3
    · cases hf
      rcases hcalls .p0 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.p0, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p0, r))))
        (modEmbedded_forall_call hemb .p0) (by rw [hemb.node_eq (.inr (.inr (.inl (.p0, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .p0 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p0)
    · cases hf
      rcases hcalls .p1 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.p1, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p1, r))))
        (modEmbedded_forall_call hemb .p1) (by rw [hemb.node_eq (.inr (.inr (.inl (.p1, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .p1 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p1)
    · cases hf
      rcases hcalls .c2 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.c2, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p2, r))))
        (modEmbedded_forall_call hemb .c2) (by rw [hemb.node_eq (.inr (.inr (.inl (.p2, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .c2 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p2)
    · cases hf
      rcases hcalls .c4 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.c4, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p3, r))))
        (modEmbedded_forall_call hemb .c4) (by rw [hemb.node_eq (.inr (.inr (.inl (.p3, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .c4 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p3)
    · cases hlb : lowerPortLookup body v k s with
      | none => rw [hlb] at hf; cases hf
      | some fb =>
        rw [hlb] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr (Sum.inr x)))
          (ih (modEmbedded_forall_body hemb) hbody hlb)

theorem modSplit_portSafeIn {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModSplit Φ M emb caller ret μ)
    {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ} {f : Raw4V → LowerModV M}
    (hf : lowerPortLookup M v k s = some f) :
    PortSafeIn Φ emb (.inr (.inl (emb (f .c)))) μ := by
  induction M generalizing caller ret with
  | noop => simp [lowerPortLookup] at hf
  | fail => exact False.elim h
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with hcond
    cases hf
    rcases h with ⟨⟨st, hc, hph⟩, hr⟩
    refine portSafeIn_of_callRaw (embC := Sum.inl) (embR := Sum.inr)
      (modEmbedded_port_call hemb) (by rw [hemb.node_eq (.inr .out)]; rfl)
      (fun heq => Raw4V.noConfusion (Sum.inr.inj (hemb.inj heq)))
      (fun u heq => Sum.noConfusion (hemb.inj heq))
      (fun _ _ _ _ r u hf' => modEmbedded_port_call_disj hemb r u hf')
      hc (Or.inr (Or.inr hph)) hr
  | seq2 m0 m1 _ ih1 =>
    rcases h with ⟨_, h0, h1⟩
    simp only [lowerPortLookup] at hf
    cases hl0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [hl0] at hf; cases hf
      exact portSafeIn_map (g := fun x => Sum.inr (Sum.inl x))
        (modIdle_portSafeIn (modEmbedded_seq2_left hemb) h0 hl0)
    | none =>
      rw [hl0] at hf
      cases hl1 : lowerPortLookup m1 v k s with
      | none => rw [hl1] at hf; cases hf
      | some f1 =>
        rw [hl1] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr x))
          (ih1 (modEmbedded_seq2_right hemb) h1 hl1)
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨_, _, ⟨hs0, hi1⟩ | ⟨hi0, hs1⟩⟩
    · simp only [lowerPortLookup] at hf
      cases hl0 : lowerPortLookup m0 v k s with
      | some f0 =>
        rw [hl0] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inl x)) (ih0 (modEmbedded_choice_left hemb) hs0 hl0)
      | none =>
        rw [hl0] at hf
        cases hl1 : lowerPortLookup m1 v k s with
        | none => rw [hl1] at hf; cases hf
        | some f1 =>
          rw [hl1] at hf; cases hf
          exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr x))
            (modIdle_portSafeIn (modEmbedded_choice_right hemb) hi1 hl1)
    · simp only [lowerPortLookup] at hf
      cases hl0 : lowerPortLookup m0 v k s with
      | some f0 =>
        rw [hl0] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inl x))
          (modIdle_portSafeIn (modEmbedded_choice_left hemb) hi0 hl0)
      | none =>
        rw [hl0] at hf
        cases hl1 : lowerPortLookup m1 v k s with
        | none => rw [hl1] at hf; cases hf
        | some f1 =>
          rw [hl1] at hf; cases hf
          exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr x)) (ih1 (modEmbedded_choice_right hemb) hs1 hl1)
  | forallVar v' s0 s1 body _ =>
    rcases h with ⟨_, _, hcalls, hraws, hbody⟩
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h0 h1 h2 h3
    · cases hf
      rcases hcalls .p0 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.p0, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p0, r))))
        (modEmbedded_forall_call hemb .p0) (by rw [hemb.node_eq (.inr (.inr (.inl (.p0, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .p0 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p0)
    · cases hf
      rcases hcalls .p1 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.p1, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p1, r))))
        (modEmbedded_forall_call hemb .p1) (by rw [hemb.node_eq (.inr (.inr (.inl (.p1, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .p1 u hf')
        hc (by rcases hph with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')) (hraws .p1)
    · cases hf
      rcases hcalls .c2 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.c2, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p2, r))))
        (modEmbedded_forall_call hemb .c2) (by rw [hemb.node_eq (.inr (.inr (.inl (.p2, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .c2 u hf')
        hc (Or.inr (Or.inr hph)) (hraws .p2)
    · cases hf
      rcases hcalls .c4 with ⟨st, hc, hph⟩
      refine portSafeIn_of_callRaw (emb := emb)
        (embC := fun u => Sum.inr (Sum.inl (ForallCallIdx.c4, u))) (embR := fun r => Sum.inr (Sum.inr (Sum.inl (ForallRawIdx.p3, r))))
        (modEmbedded_forall_call hemb .c4) (by rw [hemb.node_eq (.inr (.inr (.inl (.p3, .out))))]; rfl)
        (fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2)
        (fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))
        (fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r .c4 u hf')
        hc (Or.inr (Or.inr hph)) (hraws .p3)
    · cases hlb : lowerPortLookup body v k s with
      | none => rw [hlb] at hf; cases hf
      | some fb =>
        rw [hlb] at hf; cases hf
        exact portSafeIn_map (g := fun x => Sum.inr (Sum.inr (Sum.inr x)))
          (modIdle_portSafeIn (modEmbedded_forall_body hemb) hbody hlb)

/-! ### Section 2: `CallV` automaton token lemmas & reusable `CallPortActive` driver -/

private def checkCallTokProps : Bool :=
  (List.range 162).all fun st =>
    let tk := callTok st
    let ph := callPhase st
    let cs := callCalleeStat st
    (match tk with
     | some (.logic _) =>
         allCallLogic.all fun wL =>
           if callLogicWants wL (callMate st wL) (tk.getD (.logic .A)) then
             let st' := callIntHint st wL
             callTok st' != some (.port .caller) &&
             callTok st' != some (.port .mOut)
           else true
     | _ => true) &&
    (if tk == some (.port .caller) then
       let st' := callIntHint st .A
       match callTok st' with | some (.logic .x0) => true | _ => false
     else true) &&
    (if tk == some (.port .mOut) then
       let st' := callIntHint st .O
       match callTok st' with | some (.logic .o0) => true | _ => false
     else true) &&
    (match ph with
     | .liveUnwind => (match tk with | some (.logic _) | some (.port .ret) => true | _ => false)
     | .livePostP2 => (match tk with | some (.logic _) => true | _ => false)
     | .livePreP1 => (match tk with | some (.logic _) | some (.port .caller) => true | _ => false)
     | .livePreP2 => (match tk with | some (.logic _) | some (.port .mOut) | some (.port .mEnt) => true | _ => false)
     | .deadInside => (match tk with | some (.logic _) | some (.port .caller) | some (.port .mOut) | some (.port .mEnt) => true | _ => false)
     | _ => true) &&
    (if tk == some (.port .mEnt) then cs == .returned else true) &&
    (match ph with
     | .livePreP1 | .livePostP2 => cs == .quiet
     | .livePreP2 => cs == .returned
     | _ => true)

private theorem checkCallTokProps_eq_true : checkCallTokProps = true := by decide

theorem callCalleeStat_of_live {st : ℕ} (hst : st < 162) :
    (callPhase st = .livePreP1 → callCalleeStat st = .quiet) ∧
    (callPhase st = .livePreP2 → callCalleeStat st = .returned) ∧
    (callPhase st = .livePostP2 → callCalleeStat st = .quiet) := by
  have h := (List.all_eq_true.mp checkCallTokProps_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;> rw [hp] at h2 <;> simpa using h2

theorem callTok_after_enter {st : ℕ} (hst : st < 162)
    (htok : callTok st = some (.port .caller)) :
    callTok (callIntHint st .A) = some (.logic .x0) := by
  have h := (List.all_eq_true.mp checkCallTokProps_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true, htok, beq_self_eq_true, ↓reduceIte] at h
  have h2 := h.1.1.1.1.2
  cases h3 : callTok (callIntHint st .A) with
  | none => rw [h3] at h2; cases h2
  | some s =>
    cases s with
    | port _ => rw [h3] at h2; cases h2
    | logic u => cases u <;> rw [h3] at h2 <;> first | rfl | cases h2

theorem callTok_after_retP1 {st : ℕ} (hst : st < 162)
    (htok : callTok st = some (.port .mOut)) :
    callTok (callIntHint st .O) = some (.logic .o0) := by
  have h := (List.all_eq_true.mp checkCallTokProps_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true, htok, beq_self_eq_true, ↓reduceIte] at h
  have h2 := h.1.1.1.2
  cases h3 : callTok (callIntHint st .O) with
  | none => rw [h3] at h2; cases h2
  | some s =>
    cases s with
    | port _ => rw [h3] at h2; cases h2
    | logic u => cases u <;> rw [h3] at h2 <;> first | rfl | cases h2

theorem callTok_classify {st : ℕ} (hst : st < 162) :
    match callPhase st with
    | .liveUnwind => callTok st = some (.port .ret) ∨ ∃ u, callTok st = some (.logic u)
    | .livePostP2 => ∃ u, callTok st = some (.logic u)
    | .livePreP1 => callTok st = some (.port .caller) ∨ ∃ u, callTok st = some (.logic u)
    | .livePreP2 => callTok st = some (.port .mOut) ∨ callTok st = some (.port .mEnt) ∨ ∃ u, callTok st = some (.logic u)
    | .deadInside => callTok st = some (.port .caller) ∨ callTok st = some (.port .mOut) ∨
        callTok st = some (.port .mEnt) ∨ ∃ u, callTok st = some (.logic u)
    | _ => True := by
  have h := (List.all_eq_true.mp checkCallTokProps_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true] at h
  have h4 := h.1.1.2
  cases hph : callPhase st <;> simp only [hph] at h4 ⊢ <;> try trivial
  all_goals
    cases htk : callTok st with
    | none => rw [htk] at h4; cases h4
    | some s =>
      cases s with
      | logic u =>
        first | exact ⟨u, rfl⟩ | exact Or.inr ⟨u, rfl⟩ | exact Or.inr (Or.inr ⟨u, rfl⟩) | exact Or.inr (Or.inr (Or.inr ⟨u, rfl⟩))
      | port p =>
        rw [htk] at h4; cases p <;> simp at h4 ⊢

theorem callTok_ne_caller_mOut_of_step {st : ℕ} (hst : st < 162) {u wL : CallLogicV}
    (htok : callTok st = some (.logic u))
    (hw : callLogicWants wL (callMate st wL) (.logic u) = true) :
    callTok (callIntHint st wL) ≠ some (.port .caller) ∧
    callTok (callIntHint st wL) ≠ some (.port .mOut) := by
  have h := (List.all_eq_true.mp checkCallTokProps_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true] at h
  have h1 := h.1.1.1.1.1
  rw [htok] at h1
  have h2 := List.all_eq_true.mp h1 wL (mem_allCallLogic wL)
  simp only [Option.getD_some, hw, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h2
  exact h2

/-- Convert `PortSafeIn` inside a disjoint region into `OuterPortsSafe` witness. -/
theorem portSafeIn_to_outer {Φ : QBF} {M0 M1 : Prog Φ.qprefix.length}
    {emb0 : LowerModV M0 → LowerModV (lowerCompileProg Φ)}
    {emb1 : LowerModV M1 → LowerModV (lowerCompileProg Φ)}
    {c : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (h : PortSafeIn Φ emb1 c μ)
    (hdisj : ∀ (x : LowerModV M0) (y : LowerModV M1), emb0 x ≠ emb1 y) :
    ∃ (embC : CallV → LowerModV (lowerCompileProg Φ))
      (caller ret : LowerCoreV Φ)
      (mEnt mOut cMod : LowerModV (lowerCompileProg Φ)),
      c = .inr (.inl cMod) ∧
      CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
        caller (.inr (.inl mEnt)) (.inr (.inl mOut)) ret ∧
      ((lowerHT Φ).node (.inr (.inl mOut))).outs = [.inr (.inl (embC (.logic .O)))] ∧
      μ.val (.inr (.inl cMod)) = .inr (.inl mOut) ∧
      cMod ≠ mOut ∧
      (∀ u : CallV, cMod ≠ embC u) ∧
      (∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
        (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
        lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → embC u ≠ f' r) ∧
      CallO0Safe (fun u => .inr (.inl (embC u))) μ ∧
      (∀ x : LowerModV M0, emb0 x ≠ cMod ∧ emb0 x ≠ mOut ∧ ∀ u : CallV, emb0 x ≠ embC u) := by
  rcases h with ⟨embC, caller, ret, mEnt, mOut, cMod, h1, h2, h3, h4, h5, h6, h7, h8,
    ⟨xc, rfl⟩, ⟨xo, rfl⟩, hxu⟩
  refine ⟨embC, caller, ret, mEnt, emb1 xo, emb1 xc, h1, h2, h3, h4, h5, h6, h7, h8, fun x => ?_⟩
  exact ⟨hdisj x xc, hdisj x xo, fun u => let ⟨xu, hxu'⟩ := hxu u; hxu' ▸ hdisj x xu⟩

/-! ### Section 2b: Reusable `RawCall` driver (`CallV` wrapping `Raw4V`) -/

/-- Every port `(v, k', s') ≠ (v, kind, slot)` has a `RawCTrapSafe` witness disjoint from `embC ∪ embR`. -/
def OtherPortsSafe (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embC : CallV → LowerModV (lowerCompileProg Φ))
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ (k' : PortKind) (s' : ℕ) (c : LowerCoreV Φ),
    lowerPortCore Φ v k' s' .c = some c →
    (k' ≠ kind ∨ s' ≠ slot) →
    ∃ (embC' : CallV → LowerModV (lowerCompileProg Φ))
      (caller' ret' : LowerCoreV Φ)
      (mEnt' mOut' cMod' : LowerModV (lowerCompileProg Φ)),
      c = .inr (.inl cMod') ∧
      CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC' u)))
        caller' (.inr (.inl mEnt')) (.inr (.inl mOut')) ret' ∧
      ((lowerHT Φ).node (.inr (.inl mOut'))).outs = [.inr (.inl (embC' (.logic .O)))] ∧
      μ.val (.inr (.inl cMod')) = .inr (.inl mOut') ∧
      cMod' ≠ mOut' ∧
      (∀ u : CallV, cMod' ≠ embC' u) ∧
      (∀ (v'' : Fin Φ.qprefix.length) (k'' : PortKind) (s'' : ℕ)
        (f'' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
        lowerPortLookup (lowerCompileProg Φ) v'' k'' s'' = some f'' → embC' u ≠ f'' r) ∧
      CallO0Safe (fun u => .inr (.inl (embC' u))) μ ∧
      (∀ u : CallV, embC u ≠ cMod' ∧ embC u ≠ mOut' ∧ ∀ u' : CallV, embC u ≠ embC' u') ∧
      (∀ r : Raw4V, embR r ≠ cMod' ∧ embR r ≠ mOut' ∧ ∀ u' : CallV, embR r ≠ embC' u')

theorem otherPortsSafe_to_bitPortSafe {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {μ : Matching (LowerCoreV Φ)}
    (h : OtherPortsSafe Φ v kind slot embC embR μ) :
    BitPortSafe Φ v kind slot μ := by
  intro k' s' c hpc hne
  rcases h k' s' c hpc hne with
    ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
  exact ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem otherPortsSafe_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : OtherPortsSafe Φ v kind slot embC embR μ)
    (heq : ∀ x : LowerCoreV Φ, (∀ u : CallV, x ≠ .inr (.inl (embC u))) →
      (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
      (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) :
    OtherPortsSafe Φ v kind slot embC embR μ' := by
  intro k' s' c hpc hne
  rcases h k' s' c hpc hne with
    ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, h4, h5, h6, h7, ⟨hO, hx, hso⟩, hC, hR⟩
  have heqM : ∀ m : LowerModV (lowerCompileProg Φ),
      (∀ u, embC u ≠ m) → (∀ r, embR r ≠ m) → μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
    fun m hu hr => heq (.inr (.inl m)) (fun u heq => hu u (Sum.inl.inj (Sum.inr.inj heq)).symm)
      (fun r heq => hr r (Sum.inl.inj (Sum.inr.inj heq)).symm) (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
  refine ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, ?_, h5, h6, h7, ⟨?_, ?_, ?_, ?_⟩, hC, hR⟩
  · rw [heqM cMod' (fun u => (hC u).1) (fun r => (hR r).1)]; exact h4
  · rw [heqM (embC' (.logic .O)) (fun u => (hC u).2.2 _) (fun r => (hR r).2.2 _)]; exact hO
  · rw [heqM (embC' (.logic .x0)) (fun u => (hC u).2.2 _) (fun r => (hR r).2.2 _)]; exact hx
  · rw [heqM (embC' (.so .d)) (fun u => (hC u).2.2 _) (fun r => (hR r).2.2 _)]; exact hso.1
  · rw [heqM (embC' (.so .b)) (fun u => (hC u).2.2 _) (fun r => (hR r).2.2 _)]; exact hso.2

theorem otherBitsRest_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {a : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : OtherBitsRest Φ v a μ)
    (heq : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')), v' ≠ v →
      μ'.val (.inr (.inr ⟨v', b⟩)) = μ.val (.inr (.inr ⟨v', b⟩))) :
    OtherBitsRest Φ v a μ' :=
  fun v' hv' b => (heq v' b hv').trans (h v' hv' b)

theorem allBitsRest_congr {Φ : QBF} {a : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : AllBitsRest Φ a μ)
    (heq : ∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)),
      μ'.val (.inr (.inr ⟨v, b⟩)) = μ.val (.inr (.inr ⟨v, b⟩))) :
    AllBitsRest Φ a μ' :=
  fun v b => (heq v b).trans (h v b)

theorem raw4Rest_congr {Φ : QBF} {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : Raw4Rest embR μ)
    (heq : ∀ r : Raw4V, μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r)))) :
    Raw4Rest embR μ' :=
  ⟨by rw [heq]; exact h.1, by rw [heq]; exact h.2.1,
    ⟨by rw [heq]; exact h.2.2.1, by rw [heq]; exact h.2.2.2⟩⟩

theorem bitSplit_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (h : BitSplit Φ v kind slot embR μ)
    (heqR : ∀ r : Raw4V, μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))))
    (heqB : ∀ b : BitV (bitLen Φ v), μ'.val (.inr (.inr ⟨v, b⟩)) = μ.val (.inr (.inr ⟨v, b⟩))) :
    BitSplit Φ v kind slot embR μ' := by
  rcases h with ⟨ha, hc, hsr, hsl1, hk⟩
  refine ⟨by rw [heqR]; exact ha, by rw [heqR]; exact hc,
    ⟨by rw [heqR]; exact hsr.1, by rw [heqR]; exact hsr.2⟩,
    ⟨by unfold bitSl1; rw [heqB]; exact hsl1.1, by unfold bitSl1; rw [heqB]; exact hsl1.2⟩, ?_⟩
  cases kind with
  | f01 =>
    exact ⟨by unfold bitRing; rw [heqB]; exact hk.1,
      fun j h1 h2 h3 => by unfold bitRing; rw [heqB]; exact hk.2 j h1 h2 h3⟩
  | f10 =>
    exact ⟨by unfold bitL0; rw [heqB]; exact hk.1,
      fun j h1 h2 h3 => by unfold bitRing; rw [heqB]; exact hk.2 j h1 h2 h3⟩
  | r0 => exact fun b h1 h2 => (heqB b).trans (hk b h1 h2)
  | r1 => exact fun b h1 h2 => (heqB b).trans (hk b h1 h2)

/-- `CallV` wrapping `Raw4V`: Phase 1 active state. -/
def RawCallP1 (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embC : CallV → LowerModV (lowerCompileProg Φ))
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (valEnv : Fin Φ.qprefix.length → Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  OtherPortsSafe Φ v kind slot embC embR μ ∧
  ((∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .livePreP1 ∧ (∃ u, callTok st = some (.logic u)) ∧
      Raw4Rest embR μ ∧ AllBitsRest Φ valEnv μ) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .liveWaitP1 ∧ OtherBitsRest Φ v valEnv μ ∧
      (PortP1Active Φ v kind slot embR (embC (.logic .E)) (valEnv v) μ ∨
       (PortSpec kind (valEnv v) (portOutVal kind) ∧
        μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) ∧
        HTUniqueAt μ (.inr (.inl (embR .out))) ∧
        BitSplit Φ v kind slot embR μ))) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .livePreP2 ∧ (∃ u, callTok st = some (.logic u)) ∧
      PortSpec kind (valEnv v) (portOutVal kind) ∧
      μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) ∧
      μ.val (.inr (.inl (embR .out))) = .inr (.inl (embC (.logic .O))) ∧
      BitSplit Φ v kind slot embR μ ∧ OtherBitsRest Φ v valEnv μ) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .liveWaitP2 ∧
      PortSpec kind (valEnv v) (portOutVal kind) ∧
      PortP2Active Φ v kind slot embR (embC (.logic .O)) μ ∧
      OtherBitsRest Φ v valEnv μ) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .livePostP2 ∧ (∃ u, callTok st = some (.logic u)) ∧
      PortSpec kind (valEnv v) (portOutVal kind) ∧
      Raw4Rest embR μ ∧ AllBitsRest Φ (Function.update valEnv v (portOutVal kind)) μ))

/-- `CallV` wrapping `Raw4V`: Phase 2 (unwind) active state. -/
def RawCallP2 (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embC : CallV → LowerModV (lowerCompileProg Φ))
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (valEnv : Fin Φ.qprefix.length → Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  OtherPortsSafe Φ v kind slot embC embR μ ∧
  ∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st μ ∧
    callPhase st = .liveUnwind ∧ (∃ u, callTok st = some (.logic u)) ∧
    Raw4Rest embR μ ∧ AllBitsRest Φ valEnv μ

/-- `CallV` wrapping `Raw4V`: Dead state (trapped inside `CallV`/`Raw4V` forever). -/
def RawCallDead (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embC : CallV → LowerModV (lowerCompileProg Φ))
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (valEnv : Fin Φ.qprefix.length → Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  OtherPortsSafe Φ v kind slot embC embR μ ∧
  ((∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧
      (∃ u, callTok st = some (.logic u)) ∧ Raw4Rest embR μ ∧ AllBitsRest Φ valEnv μ) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .deadWaitP1 ∧ OtherBitsRest Φ v valEnv μ ∧
      (PortP1Active Φ v kind slot embR (embC (.logic .E)) (valEnv v) μ ∨
       (μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) ∧
        HTUniqueAt μ (.inr (.inl (embR .out))) ∧
        BitSplit Φ v kind slot embR μ))) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧
      (∃ u, callTok st = some (.logic u)) ∧
      μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) ∧
      μ.val (.inr (.inl (embR .out))) = .inr (.inl (embC (.logic .O))) ∧
      BitSplit Φ v kind slot embR μ ∧ OtherBitsRest Φ v valEnv μ) ∨
   (∃ st, CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st μ ∧
      callPhase st = .deadWaitP2 ∧
      PortP2Active Φ v kind slot embR (embC (.logic .O)) μ ∧
      OtherBitsRest Φ v valEnv μ))

private def checkCallTokExtra : Bool :=
  (List.range 162).all fun st =>
    (if callTok st == some (.logic .E) then
      callCalleeStat st == .quiet && (callPhase st == .livePreP1 || callPhase st == .deadInside)
    else true) &&
    (if callTok st == some (.logic .B) then
      callCalleeStat st == .quiet && callPhase st == .livePostP2
    else true) &&
    (allCallLogic.all fun wL =>
      (if callMate st wL == .port .caller then wL == .A else true) &&
      (if callMate st wL == .port .mOut then wL == .O else true)) &&
    (if callMate st .E == .port .mEnt then callCalleeStat st != .quiet else true) &&
    (if callMate st .B == .port .ret && callCalleeStat st == .quiet then
      callTok st != some (.port .caller) && callTok st != some (.port .mOut)
    else true)

private theorem checkCallTokExtra_eq_true : checkCallTokExtra = true := by decide

theorem callTok_phase_of_E {st : ℕ} (hst : st < 162) (htok : callTok st = some (.logic .E)) :
    callCalleeStat st = .quiet ∧ (callPhase st = .livePreP1 ∨ callPhase st = .deadInside) := by
  have h := (List.all_eq_true.mp checkCallTokExtra_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true, htok, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem callTok_phase_of_B {st : ℕ} (hst : st < 162) (htok : callTok st = some (.logic .B)) :
    callCalleeStat st = .quiet ∧ callPhase st = .livePostP2 := by
  have h := (List.all_eq_true.mp checkCallTokExtra_eq_true) st (List.mem_range.mpr hst)
  simp only [Bool.and_eq_true, htok, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact h.1.1.1.2

theorem callAt_step_no_caller_mOut {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st st' : ℕ}
    {μ μ' : Matching C} {u : CallLogicV}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some (.logic u))
    (hstep : HTStep G μ μ')
    (hc' : CallAt emb caller mEnt mOut ret st' μ')
    (hcs' : callCalleeStat st' = callCalleeStat st) :
    callTok st' ≠ some (.port .caller) ∧ callTok st' ≠ some (.port .mOut) := by
  have hu : HTUniqueAt μ (emb (.logic u)) := by have := hc.2.2.2.2.2; rw [htok] at this; exact this
  have haux : ∀ p : CallPort, p = .caller ∨ p = .mOut → callTok st' ≠ some (.port p) := by
    intro p hp htp
    have hup : HTUniqueAt μ' (callRefVal emb caller mEnt mOut ret (.port p)) := by
      have := hc'.2.2.2.2.2; rw [htp] at this; exact this
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', hsw, _, _, _⟩
    have hw_eq : μ.val w = callRefVal emb caller mEnt mOut ret (.port p) :=
      (hup (μ.val w)).mp ((hu' (μ.val w)).mpr rfl)
    rw [callEmb_node hemb (.logic u)] at hw_out
    have hmem : (∃ wL : CallLogicV, w = emb (.logic wL)) ∨
        w = emb (.so .d) ∨ w = emb (.sg .d) ∨ w = emb (.sr .d) ∨
        (u = .E ∧ w = mEnt) ∨ (u = .B ∧ w = ret) := by
      cases u <;> simp [callHTNode, HTNode.outs, optToList] at hw_out
      all_goals try (rcases hw_out with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

    rcases hmem with ⟨wL, rfl⟩ | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hm := hc.2.1 wL; rw [hw_eq] at hm
      have hcm := callRefVal_inj hemb hm.symm
      have he := (List.all_eq_true.mp checkCallTokExtra_eq_true) st (List.mem_range.mpr hc.1)
      simp only [Bool.and_eq_true, List.all_eq_true] at he
      have hwl := he.1.1.2 wL (mem_allCallLogic wL)
      rcases hp with rfl | rfl
      · have hA : wL = .A := by simpa [hcm] using hwl.1
        subst hA
        rcases hmw with ⟨_, hout⟩ | ⟨_, hhi⟩
        · rw [hw_eq, callEmb_node hemb (.logic .A)] at hout
          simp [callHTNode, HTNode.outs, optToList, callRefVal] at hout
          exact (hemb.2.1 (.logic .x0)).1 hout.symm
        · rw [hw_eq, callEmb_node hemb (.logic .A)] at hhi
          simp [callHTNode, callRefVal] at hhi
      · have hO : wL = .O := by simpa [hcm] using hwl.2
        subst hO
        rcases hmw with ⟨_, hout⟩ | ⟨_, hhi⟩
        · rw [hw_eq, callEmb_node hemb (.logic .O)] at hout
          simp [callHTNode, HTNode.outs, optToList, callRefVal] at hout
          exact (hemb.2.1 (.logic .o0)).2.2.1 hout.symm
        · rw [hw_eq, callEmb_node hemb (.logic .O)] at hhi
          simp [callHTNode, callRefVal] at hhi
    · rw [hc.2.2.1.1] at hw_eq
      rcases hp with rfl | rfl
      · exact (hemb.2.1 (.so .a)).1 hw_eq
      · exact (hemb.2.1 (.so .a)).2.2.1 hw_eq
    · rw [hc.2.2.2.1.1] at hw_eq
      rcases hp with rfl | rfl
      · exact (hemb.2.1 (.sg .a)).1 hw_eq
      · exact (hemb.2.1 (.sg .a)).2.2.1 hw_eq
    · rw [hc.2.2.2.2.1.1] at hw_eq
      rcases hp with rfl | rfl
      · exact (hemb.2.1 (.sr .a)).1 hw_eq
      · exact (hemb.2.1 (.sr .a)).2.2.1 hw_eq
    · have hE' : callMate st' .E = .port .mEnt := by
        have h1 := hc'.2.1 .E; rw [hsw] at h1; exact callRefVal_inj hemb h1.symm
      have he := (List.all_eq_true.mp checkCallTokExtra_eq_true) st' (List.mem_range.mpr hc'.1)
      simp only [Bool.and_eq_true, hE', beq_self_eq_true, ↓reduceIte, bne_iff_ne] at he
      exact he.1.2 (hcs'.trans (callTok_phase_of_E hc.1 htok).1)
    · have hB' : callMate st' .B = .port .ret := by
        have h1 := hc'.2.1 .B; rw [hsw] at h1; exact callRefVal_inj hemb h1.symm
      have hcsq : callCalleeStat st' = .quiet := hcs'.trans (callTok_phase_of_B hc.1 htok).1
      have he := (List.all_eq_true.mp checkCallTokExtra_eq_true) st' (List.mem_range.mpr hc'.1)
      simp only [Bool.and_eq_true, hB', hcsq, beq_self_eq_true, Bool.and_self, ↓reduceIte, bne_iff_ne] at he
      rcases hp with rfl | rfl
      · exact he.2.1 htp
      · exact he.2.2 htp
  exact ⟨haux .caller (Or.inl rfl), haux .mOut (Or.inr rfl)⟩

theorem callAt_not_stable_logic {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ} {μ : Matching C}
    {u : CallLogicV}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some (.logic u))
    (hE : u = .E → HTMatchedWants G mEnt (μ.val mEnt) (emb (.logic .E)))
    (hB : u = .B → HTMatchedWants G ret (μ.val ret) (emb (.logic .B))) :
    ¬ HTStable G μ := by
  have hu : HTUniqueAt μ (emb (.logic u)) := by have := hc.2.2.2.2.2; rw [htok] at this; exact this
  by_cases huE : u = .E
  · subst huE; exact ht_not_stable_of_matchedWants hu (hE rfl)
  · by_cases huB : u = .B
    · subst huB; exact ht_not_stable_of_matchedWants hu (hB rfl)
    · exact callAt_not_stable hemb hc htok (fun h => huE (CallRef.logic.inj h))
        (fun h => huB (CallRef.logic.inj h)) (fun h => CallRef.noConfusion h) (fun h => CallRef.noConfusion h)

theorem raw4Rest_wants_cE {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {μ : Matching (LowerCoreV Φ)}
    (hembR : Raw4Embedded Φ v kind slot embR cE cO) (hraw : Raw4Rest embR μ) :
    HTMatchedWants (lowerHT Φ) (.inr (.inl (embR .ent)))
      (μ.val (.inr (.inl (embR .ent)))) (.inr (.inl cE)) := by
  left
  rw [hembR.2 .ent, hraw.1]
  simp [raw4HTNode, HTNode.outs, optToList]

theorem rawCall_not_stable_atOut {Φ : QBF}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hc : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st μ)
    (hph : callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)
    (hu : HTUniqueAt μ (.inr (.inl (embR .out)))) :
    ¬ HTStable (lowerHT Φ) μ := by
  have hb := callState_phase_basic hc.1
  have hO : μ.val (.inr (.inl (embC (.logic .O)))) = .inr (.inl (embC (.logic .o0))) := by
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .O, hb.2.2.2]; rfl)
  refine ht_not_stable_of_matchedWants (w := .inr (.inl (embC (.logic .O)))) hu (Or.inl ?_)
  rw [callEmb_node hembC (.logic .O), hO]
  simp [callHTNode, HTNode.outs, optToList]

theorem rawCallP1_not_stable {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (h : RawCallP1 Φ v kind slot embC embR caller ret valEnv μ)
    (hret : HTMatchedWants (lowerHT Φ) ret (μ.val ret) (.inr (.inl (embC (.logic .B))))) :
    ¬ HTStable (lowerHT Φ) μ := by
  rcases h.2 with ⟨st, hc, hph, ⟨u, htok⟩, hraw, _⟩ | ⟨st, hc, hph, _, hp1 | ⟨_, _, hu, _⟩⟩ |
      ⟨st, hc, hph, ⟨u, htok⟩, _, _, _, _, _⟩ | ⟨st, hc, _, _, hp2, _⟩ | ⟨st, hc, hph, ⟨u, htok⟩, _, _, _⟩
  · exact callAt_not_stable_logic hembC hc htok (fun _ => raw4Rest_wants_cE hembR hraw)
      (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
  · exact portP1Active_not_stable hembR hp1
  · exact rawCall_not_stable_atOut hembC hc (Or.inl hph) hu
  · exact callAt_not_stable_logic hembC hc htok
      (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
      (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
  · exact portP2Active_not_stable hembR hp2
  · exact callAt_not_stable_logic hembC hc htok
      (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
      (fun _ => hret)

theorem rawCallP2_not_stable {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (h : RawCallP2 Φ v kind slot embC embR caller ret valEnv μ) :
    ¬ HTStable (lowerHT Φ) μ := by
  rcases h.2 with ⟨st, hc, hph, ⟨u, htok⟩, _, _⟩
  exact callAt_not_stable_logic hembC hc htok
    (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
    (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)

theorem rawCallDead_not_stable {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (h : RawCallDead Φ v kind slot embC embR caller ret valEnv μ) :
    ¬ HTStable (lowerHT Φ) μ := by
  rcases h.2 with ⟨st, hc, hph, _, ⟨u, htok⟩, hraw, _⟩ | ⟨st, hc, hph, _, hp1 | ⟨_, hu, _⟩⟩ |
      ⟨st, hc, hph, hcs, ⟨u, htok⟩, _, _, _, _⟩ | ⟨st, hc, _, hp2, _⟩
  · exact callAt_not_stable_logic hembC hc htok (fun _ => raw4Rest_wants_cE hembR hraw)
      (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
  · exact portP1Active_not_stable hembR hp1
  · exact rawCall_not_stable_atOut hembC hc (Or.inr hph) hu
  · exact callAt_not_stable_logic hembC hc htok
      (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).1; rw [hcs] at this; cases this)
      (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
  · exact portP2Active_not_stable hembR hp2

private theorem raw4Rest_ne_single {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {x : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hembR : Raw4Embedded Φ v kind slot embR cE cO)
    (hraw : Raw4Rest embR μ) (hx : μ.val x = x) :
    ∀ r : Raw4V, x ≠ .inr (.inl (embR r)) := by
  have hinj : Function.Injective embR := fun r1 r2 heq =>
    lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
  intro r heq; subst heq
  cases r with
  | ent => exact Raw4V.noConfusion (hinj (Sum.inl.inj (Sum.inr.inj (hraw.1.symm.trans hx))))
  | a =>
    have h1 : μ.val (.inr (.inl (embR .a))) = .inr (.inl (embR .ent)) := by rw [← hraw.1, μ.prop]
    exact Raw4V.noConfusion (hinj (Sum.inl.inj (Sum.inr.inj (h1.symm.trans hx))))
  | c => exact Raw4V.noConfusion (hinj (Sum.inl.inj (Sum.inr.inj (hraw.2.1.symm.trans hx))))
  | out =>
    have h1 : μ.val (.inr (.inl (embR .out))) = .inr (.inl (embR .c)) := by rw [← hraw.2.1, μ.prop]
    exact Raw4V.noConfusion (hinj (Sum.inl.inj (Sum.inr.inj (h1.symm.trans hx))))
  | sr s =>
    have hsd : μ.val (.inr (.inl (embR (.sr .d)))) = .inr (.inl (embR (.sr .a))) := hraw.2.2.1
    have hsb : μ.val (.inr (.inl (embR (.sr .b)))) = .inr (.inl (embR (.sr .c))) := hraw.2.2.2
    cases s with
    | d => exact SinkV.noConfusion (Raw4V.sr.inj (hinj (Sum.inl.inj (Sum.inr.inj (hsd.symm.trans hx)))))
    | a =>
      have h1 : μ.val (.inr (.inl (embR (.sr .a)))) = .inr (.inl (embR (.sr .d))) := by rw [← hsd, μ.prop]
      exact SinkV.noConfusion (Raw4V.sr.inj (hinj (Sum.inl.inj (Sum.inr.inj (h1.symm.trans hx)))))
    | b => exact SinkV.noConfusion (Raw4V.sr.inj (hinj (Sum.inl.inj (Sum.inr.inj (hsb.symm.trans hx)))))
    | c =>
      have h1 : μ.val (.inr (.inl (embR (.sr .c)))) = .inr (.inl (embR (.sr .b))) := by rw [← hsb, μ.prop]
      exact SinkV.noConfusion (Raw4V.sr.inj (hinj (Sum.inl.inj (Sum.inr.inj (h1.symm.trans hx)))))

private theorem allBitsRest_ne_single {Φ : QBF} {a : Fin Φ.qprefix.length → Bool}
    {x : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hbits : AllBitsRest Φ a μ) (hx : μ.val x = x) :
    ∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)), x ≠ .inr (.inr ⟨v, b⟩) := by
  intro v b heq; subst heq
  have h1 := (hbits v b).symm.trans hx
  exact bitPartner_ne (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) (a v) b
    (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h1))).2)

private theorem otherPortsSafe_congr_enter {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (hsafe : OtherPortsSafe Φ v kind slot embC embR μ)
    (hu : HTUniqueAt μ caller)
    (hgrab : μ'.val caller = .inr (.inl (embC (.logic .A))))
    (hframe : ∀ x, x ≠ caller → (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) :
    OtherPortsSafe Φ v kind slot embC embR μ' := by
  intro k' s' c hpc hne
  rcases hsafe k' s' c hpc hne with
    ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, h4, h5, h6, h7, ⟨hO, hx, hso⟩, hC, hR⟩
  have hcs : μ.val caller = caller := (hu caller).mpr rfl
  have hne_s : ∀ m : LowerModV (lowerCompileProg Φ), μ.val (.inr (.inl m)) ≠ .inr (.inl m) →
      (∀ u, embC u ≠ m) → μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
    fun m hm huC => hframe (.inr (.inl m)) (fun heq => hm (heq ▸ hcs))
      (fun u heq => huC u (Sum.inl.inj (Sum.inr.inj heq)).symm)
  refine ⟨embC', caller', ret', mEnt', mOut', cMod', h1, h2, h3, ?_, h5, h6, h7, ⟨?_, ?_, ?_, ?_⟩, hC, hR⟩
  · rw [hne_s cMod' (by rw [h4]; exact fun heq => h5 (Sum.inl.inj (Sum.inr.inj heq)).symm) (fun u => (hC u).1)]; exact h4
  · rw [hne_s (embC' (.logic .O)) (by rw [hO]; exact fun heq => CallLogicV.noConfusion (CallV.logic.inj (h2.1 heq)))
      (fun u => (hC u).2.2 _)]; exact hO
  · dsimp only
    by_cases heq : .inr (.inl (embC' (.logic .x0))) = caller
    · rw [heq, hgrab]; exact fun h => (hC (.logic .A)).2.2 (.logic .g) (Sum.inl.inj (Sum.inr.inj h))
    · rw [hframe _ heq (fun u h => (hC u).2.2 _ (Sum.inl.inj (Sum.inr.inj h)).symm)]; exact hx
  · rw [hne_s (embC' (.so .d)) (by rw [hso.1]; exact fun heq => SinkV.noConfusion (CallV.so.inj (h2.1 heq)))
      (fun u => (hC u).2.2 _)]; exact hso.1
  · rw [hne_s (embC' (.so .b)) (by rw [hso.2]; exact fun heq => SinkV.noConfusion (CallV.so.inj (h2.1 heq)))
      (fun u => (hC u).2.2 _)]; exact hso.2

/-- Enter a `RawCall` from idle (`idleClean` → `RawCallP1`, `idleDirty` → `RawCallDead`)
    on the step where `caller` (uniquely single) grabs `embC (.logic .A)`. -/
theorem rawCall_enter {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (hdisj : ∀ (u : CallV) (r : Raw4V), embC u ≠ embR r)
    (hc : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty)
    (hraw : Raw4Rest embR μ)
    (hbits : AllBitsRest Φ valEnv μ)
    (hsafe : OtherPortsSafe Φ v kind slot embC embR μ)
    (hu : HTUniqueAt μ caller)
    (hgrab : μ'.val (.inr (.inl (embC (.logic .A)))) = caller)
    (hu' : HTUniqueAt μ' (μ.val (.inr (.inl (embC (.logic .A))))))
    (hoth : ∀ x, x ≠ caller → x ≠ .inr (.inl (embC (.logic .A))) →
      x ≠ μ.val (.inr (.inl (embC (.logic .A)))) → μ'.val x = μ.val x) :
    (RawCallP1 Φ v kind slot embC embR caller ret valEnv μ' ∨
     RawCallDead Φ v kind slot embC embR caller ret valEnv μ') ∧
    (∀ x, x ≠ caller → (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) := by
  have ⟨hc1, htok1, hcs1, hph1⟩ := callAt_enter hc hph hu
  have hA_eq : μ.val (.inr (.inl (embC (.logic .A)))) = .inr (.inl (embC (.logic .x0))) := by
    have hb := callState_phase_basic hc.1
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl)
  have hframe_ext : ∀ x, x ≠ caller → (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x :=
    fun x h1 h2 => hoth x h1 (h2 (.logic .A)) (by rw [hA_eq]; exact h2 (.logic .x0))
  have hmwA : HTMatchedWants (lowerHT Φ) (.inr (.inl (embC (.logic .A))))
      (μ.val (.inr (.inl (embC (.logic .A))))) caller := by
    left; rw [callEmb_node hembC (.logic .A), hA_eq]; simp [callHTNode, HTNode.outs, optToList]
  have hsw : μ'.val caller = .inr (.inl (embC (.logic .A))) := by rw [← hgrab, μ'.prop]
  have hmwu : μ'.val (μ.val (.inr (.inl (embC (.logic .A))))) = μ.val (.inr (.inl (embC (.logic .A)))) :=
    (hu' _).mpr rfl
  have ⟨hc2, _, hcs2, hph2⟩ := callAt_step_int hembC hc1 htok1 (by decide) (by decide)
    hmwA hu' hsw hgrab hmwu hoth
  have htok2 : callTok (callIntHint (callEnterHint st) .A) = some (.logic .x0) :=
    callTok_after_enter hc1.1 htok1
  have hcs_self : μ.val caller = caller := (hu caller).mpr rfl
  have hraw' : Raw4Rest embR μ' := raw4Rest_congr hraw fun r =>
    hframe_ext _ (fun heq => raw4Rest_ne_single hembR hraw hcs_self r heq.symm)
      (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
  have hbits' : AllBitsRest Φ valEnv μ' := allBitsRest_congr hbits fun v' b =>
    hframe_ext _ (fun heq => allBitsRest_ne_single hbits hcs_self v' b heq.symm)
      (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
  have hsafe' : OtherPortsSafe Φ v kind slot embC embR μ' :=
    otherPortsSafe_congr_enter hsafe hu hsw hframe_ext
  refine ⟨?_, hframe_ext⟩
  rcases hph with h | h
  · have hph1' := hph1.1 h
    rw [hph1'] at hph2
    cases hph2' : callPhase (callIntHint (callEnterHint st) .A) <;> rw [hph2'] at hph2
    all_goals try cases hph2
    · exact Or.inl ⟨hsafe', Or.inl ⟨_, hc2, hph2', ⟨.x0, htok2⟩, hraw', hbits'⟩⟩
    · exact Or.inr ⟨hsafe', Or.inl ⟨_, hc2, hph2', hcs2.trans hcs1, ⟨.x0, htok2⟩, hraw', hbits'⟩⟩
  · have hph1' := hph1.2 h
    rw [hph1'] at hph2
    cases hph2' : callPhase (callIntHint (callEnterHint st) .A) <;> rw [hph2'] at hph2
    all_goals try cases hph2
    · exact Or.inr ⟨hsafe', Or.inl ⟨_, hc2, hph2', hcs2.trans hcs1, ⟨.x0, htok2⟩, hraw', hbits'⟩⟩

/-- Enter `RawCallP2` from `.liveReturned` when `A` becomes uniquely single. -/
theorem rawCallP2_enter {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hc : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st μ)
    (hph : callPhase st = .liveReturned)
    (hraw : Raw4Rest embR μ)
    (hbits : AllBitsRest Φ valEnv μ)
    (hsafe : OtherPortsSafe Φ v kind slot embC embR μ)
    (hu : HTUniqueAt μ (.inr (.inl (embC (.logic .A))))) :
    RawCallP2 Φ v kind slot embC embR caller ret valEnv μ := by
  have ⟨hc1, htok1, _, hph1⟩ := callAt_unwind hc hph hu (fun _ _ => rfl)
  exact ⟨hsafe, _, hc1, hph1, ⟨.A, htok1⟩, hraw, hbits⟩

/-- Step `RawCallP2`: either `BitDead`, stays in `RawCallP2`, enters `RawCallDead`,
    or exits with `CallAt` idle (`idleClean ∨ idleDirty`) + `Raw4Rest` + `HTUniqueAt μ' ret`. -/
theorem rawCallP2_step {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hdisj : ∀ (u : CallV) (r : Raw4V), embC u ≠ embR r)
    (h : RawCallP2 Φ v kind slot embC embR caller ret valEnv μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (RawCallP2 Φ v kind slot embC embR caller ret valEnv μ' ∧
      ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) ∨
    (RawCallDead Φ v kind slot embC embR caller ret valEnv μ' ∧
      ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) ∨
    ((∃ st', CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st' μ' ∧
        (callPhase st' = .idleClean ∨ callPhase st' = .idleDirty)) ∧
      HTUniqueAt μ' ret ∧ Raw4Rest embR μ' ∧ AllBitsRest Φ valEnv μ' ∧
      ∀ x, x ≠ ret → (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) := by
  rcases h with ⟨hsafe, st, hc, hph, ⟨u, htok⟩, hraw, hbits⟩
  have hcs : callCalleeStat st = .quiet := by
    have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.2.1
  rcases callAt_step_logic hembC hc htok hstep with
    ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
    ⟨_, _, hbad, _, _, _, _, _⟩ | ⟨_, _, hbad, _, _, _, _, _, _⟩
  · -- Internal step of CallV from liveUnwind
    have hph_cases : callPhase st' = .liveUnwind ∨ callPhase st' = .deadInside := by
      rw [hph] at hph'
      cases hph2 : callPhase st' <;> rw [hph2] at hph' <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hph'
    have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
    have hno_me : callTok st' ≠ some (.port .mEnt) := by
      intro hte
      have hcs_m := (List.all_eq_true.mp checkCallTokProps_eq_true) st' (List.mem_range.mpr hc'.1)
      simp only [Bool.and_eq_true, hte, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcs_m
      have := hcs_m.1.2.symm.trans (hcs'.trans hcs); cases this
    have hframe_noret : ∀ x, x ≠ ret → (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x := by
      intro x hxret hxC
      by_cases h1 : x = caller
      · subst h1; exact (hports .caller).resolve_right hno_cm.1
      · by_cases h2 : x = .inr (.inl (embR .ent))
        · subst h2; exact (hports .mEnt).resolve_right hno_me
        · by_cases h3 : x = .inr (.inl (embR .out))
          · subst h3; exact (hports .mOut).resolve_right hno_cm.2
          · exact hframe0 x hxC h1 h2 h3 hxret
    have hret_eq_B : μ.val ret = .inr (.inl (embC (.logic .B))) := by
      have hb0 := callState_phase_basic hc.1; rw [hph] at hb0
      have hne_ret : callTok st ≠ some (.port .ret) := by rw [htok]; intro h; cases h
      have hB := hb0.2.2.1; simp only [hne_ret, ↓reduceIte] at hB
      have h1 := hc.2.1 .B; rw [hB] at h1; simp only [callRefVal] at h1; rw [← h1, μ.prop]
    have hret_ne_R : ∀ r : Raw4V, .inr (.inl (embR r)) ≠ ret := by
      intro r heq
      have h1 : μ.val (.inr (.inl (embR r))) = .inr (.inl (embC (.logic .B))) := heq ▸ hret_eq_B
      cases r with
      | ent => rw [hraw.1] at h1; exact hdisj (.logic .B) .a (Sum.inl.inj (Sum.inr.inj h1)).symm
      | a =>
        have h2 : μ.val (.inr (.inl (embR .a))) = .inr (.inl (embR .ent)) := by rw [← hraw.1, μ.prop]
        rw [h2] at h1; exact hdisj (.logic .B) .ent (Sum.inl.inj (Sum.inr.inj h1)).symm
      | c => rw [hraw.2.1] at h1; exact hdisj (.logic .B) .out (Sum.inl.inj (Sum.inr.inj h1)).symm
      | out =>
        have h2 : μ.val (.inr (.inl (embR .out))) = .inr (.inl (embR .c)) := by rw [← hraw.2.1, μ.prop]
        rw [h2] at h1; exact hdisj (.logic .B) .c (Sum.inl.inj (Sum.inr.inj h1)).symm
      | sr s =>
        have hsd : μ.val (.inr (.inl (embR (.sr .d)))) = .inr (.inl (embR (.sr .a))) := hraw.2.2.1
        have hsb : μ.val (.inr (.inl (embR (.sr .b)))) = .inr (.inl (embR (.sr .c))) := hraw.2.2.2
        cases s with
        | d => rw [hsd] at h1; exact hdisj (.logic .B) (.sr .a) (Sum.inl.inj (Sum.inr.inj h1)).symm
        | a =>
          have h2 : μ.val (.inr (.inl (embR (.sr .a)))) = .inr (.inl (embR (.sr .d))) := by rw [← hsd, μ.prop]
          rw [h2] at h1; exact hdisj (.logic .B) (.sr .d) (Sum.inl.inj (Sum.inr.inj h1)).symm
        | b => rw [hsb] at h1; exact hdisj (.logic .B) (.sr .c) (Sum.inl.inj (Sum.inr.inj h1)).symm
        | c =>
          have h2 : μ.val (.inr (.inl (embR (.sr .c)))) = .inr (.inl (embR (.sr .b))) := by rw [← hsb, μ.prop]
          rw [h2] at h1; exact hdisj (.logic .B) (.sr .b) (Sum.inl.inj (Sum.inr.inj h1)).symm
    have hret_ne_bit : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')),
        .inr (.inr ⟨v', b⟩) ≠ ret := fun v' b heq => by
      have h1 := (hbits v' b).symm.trans (heq ▸ hret_eq_B)
      exact Sum.noConfusion (Sum.inr.inj h1)
    have hraw' : Raw4Rest embR μ' := raw4Rest_congr hraw fun r =>
      hframe_noret _ (hret_ne_R r) (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
    have hbits' : AllBitsRest Φ valEnv μ' := allBitsRest_congr hbits fun v' b =>
      hframe_noret _ (hret_ne_bit v' b) (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
    rcases hph_cases with hp | hp
    · have hcls := callTok_classify hc'.1; rw [hp] at hcls
      rcases hcls with hret | ⟨u', htok'⟩
      · have ⟨_, _, hph2', hc2, _, _⟩ := callAt_finishT4 hc' hret
        have hu_ret : HTUniqueAt μ' ret := by have := hc'.2.2.2.2.2; rw [hret] at this; exact this
        exact Or.inr (Or.inr (Or.inr ⟨⟨_, hc2, hph2'⟩, hu_ret, hraw', hbits', hframe_noret⟩))
      · have hframe_all : ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x := by
          intro x hxC
          by_cases hxr : x = ret
          · subst hxr; exact (hports .ret).resolve_right (by rw [htok']; intro h; cases h)
          · exact hframe_noret x hxr hxC
        have hsafe' := otherPortsSafe_congr hsafe fun x hC _ _ => hframe_all x hC
        exact Or.inr (Or.inl ⟨⟨hsafe', _, hc', hp, ⟨u', htok'⟩, hraw', hbits'⟩, hframe_all⟩)
    · have hcls := callTok_classify hc'.1; rw [hp] at hcls
      rcases hcls with h1 | h2 | h3 | ⟨u', htok'⟩
      · exact absurd h1 hno_cm.1
      · exact absurd h2 hno_cm.2
      · exact absurd h3 hno_me
      · have hframe_all : ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x := by
          intro x hxC
          by_cases hxr : x = ret
          · subst hxr; exact (hports .ret).resolve_right (by rw [htok']; intro h; cases h)
          · exact hframe_noret x hxr hxC
        have hsafe' := otherPortsSafe_congr hsafe fun x hC _ _ => hframe_all x hC
        exact Or.inr (Or.inr (Or.inl ⟨⟨hsafe', Or.inl ⟨_, hc', hp, hcs'.trans hcs, ⟨u', htok'⟩, hraw', hbits'⟩⟩, hframe_all⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
  · exfalso; rw [hph] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · exfalso; rw [hph] at hbad; cases hbad

private theorem rawCall_step_atOut {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (hc : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st μ)
    (hph : callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)
    (hu : HTUniqueAt μ (.inr (.inl (embR .out))))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    let st2 := callIntHint (callRetP1Hint st) .O
    CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
      (.inr (.inl (embR .out))) ret st2 μ' ∧
    callTok st2 = some (.logic .o0) ∧
    callCalleeStat st2 = .returned ∧
    (callPhase st = .liveWaitP1 → callPhase st2 = .livePreP2 ∨ callPhase st2 = .deadInside) ∧
    (callPhase st = .deadWaitP1 → callPhase st2 = .deadInside) ∧
    μ'.val (.inr (.inl (embR .out))) = .inr (.inl (embC (.logic .O))) ∧
    (∀ x, x ≠ .inr (.inl (embR .out)) → (∀ u : CallV, x ≠ .inr (.inl (embC u))) → μ'.val x = μ.val x) := by
  have ⟨hc1, htok1, hcs1, hph1⟩ := callAt_retP1 hc hph hu
  have hO_eq : μ.val (.inr (.inl (embC (.logic .O)))) = .inr (.inl (embC (.logic .o0))) := by
    have hb := callState_phase_basic hc.1
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .O, hb.2.2.2]; rfl)
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', hsw, hws, hmwu, hoth⟩
  rw [hembR.2 .out] at hw_out
  simp only [raw4HTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
  subst hw_out
  have ⟨hc2, _, hcs2, hph2⟩ := callAt_step_int hembC hc1 htok1 (by decide) (by decide)
    hmw hu' hsw hws hmwu hoth
  have htok2 : callTok (callIntHint (callRetP1Hint st) .O) = some (.logic .o0) :=
    callTok_after_retP1 hc1.1 htok1
  have hframe : ∀ x, x ≠ .inr (.inl (embR .out)) → (∀ u : CallV, x ≠ .inr (.inl (embC u))) →
      μ'.val x = μ.val x := fun x h1 h2 =>
    hoth x h1 (h2 (.logic .O)) (by rw [hO_eq]; exact h2 (.logic .o0))
  refine ⟨hc2, htok2, hcs2.trans hcs1, ?_, ?_, hsw, hframe⟩
  · intro h1
    have hp1 := hph1.1 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callRetP1Hint st) .O) <;> rw [hp2] at hph2 <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases hph2
  · intro h1
    have hp1 := hph1.2 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callRetP1Hint st) .O) <;> rw [hp2] at hph2 <;>
      first | rfl | cases hph2

private theorem rawCall_enter_rawP1 {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {valEnv : Fin Φ.qprefix.length → Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (hdisj : ∀ (u : CallV) (r : Raw4V), embC u ≠ embR r)
    (hraw : Raw4Rest embR μ)
    (hbits : AllBitsRest Φ valEnv μ)
    (hsafe : OtherPortsSafe Φ v kind slot embC embR μ)
    (hu' : HTUniqueAt μ' (μ.val (.inr (.inl (embR .ent)))))
    (hws : μ'.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))))
    (hoth : ∀ x, x ≠ .inr (.inl (embC (.logic .E))) → x ≠ .inr (.inl (embR .ent)) →
      x ≠ μ.val (.inr (.inl (embR .ent))) → μ'.val x = μ.val x) :
    PortP1Active Φ v kind slot embR (embC (.logic .E)) (valEnv v) μ' ∧
    OtherBitsRest Φ v valEnv μ' ∧
    OtherPortsSafe Φ v kind slot embC embR μ' ∧
    (∀ x, x ≠ .inr (.inl (embC (.logic .E))) → (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
      μ'.val x = μ.val x) := by
  have hinjR : Function.Injective embR := fun r1 r2 heq =>
    lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
  have hframe : ∀ x, x ≠ .inr (.inl (embC (.logic .E))) → (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
      μ'.val x = μ.val x := fun x hE hR =>
    hoth x hE (hR .ent) (by rw [hraw.1]; exact hR .a)
  have hsafe' : OtherPortsSafe Φ v kind slot embC embR μ' :=
    otherPortsSafe_congr hsafe fun x hC hR _ => hframe x (hC (.logic .E)) hR
  have hbits' : AllBitsRest Φ valEnv μ' := allBitsRest_congr hbits fun v' b =>
    hframe _ (fun heq => Sum.noConfusion (Sum.inr.inj heq)) (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
  have hotherR : ∀ r : Raw4V, r ≠ .ent → r ≠ .a →
      μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := fun r h1 h2 =>
    hoth _ (fun heq => hdisj (.logic .E) r (Sum.inl.inj (Sum.inr.inj heq)).symm)
      (fun heq => h1 (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
      (by rw [hraw.1]; exact fun heq => h2 (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
  have huA : HTUniqueAt μ' (.inr (.inl (embR .a))) := by rw [hraw.1] at hu'; exact hu'
  refine ⟨⟨hws, by rw [hotherR .c (by decide) (by decide)]; exact hraw.2.1,
    ⟨by rw [hotherR (.sr .d) (by decide) (by decide)]; exact hraw.2.2.1,
     by rw [hotherR (.sr .b) (by decide) (by decide)]; exact hraw.2.2.2⟩,
    ⟨by unfold bitSl1; exact hbits' v (.sl1 .d), by unfold bitSl1; exact hbits' v (.sl1 .b)⟩,
    otherPortsSafe_to_bitPortSafe hsafe',
    Or.inl ⟨huA, hbits' v⟩⟩,
    fun v' _ => hbits' v', hsafe', hframe⟩

private theorem rawCall_step_frame_not_ret {C : Type*} {embC : CallV → C} {caller mEnt mOut ret : C}
    {st' : ℕ} {μ μ' : Matching C}
    (hframe0 : ∀ x, (∀ v : CallV, x ≠ embC v) → x ≠ caller → x ≠ mEnt → x ≠ mOut → x ≠ ret →
      μ'.val x = μ.val x)
    (hports : ∀ p : CallPort, μ'.val (callRefVal embC caller mEnt mOut ret (.port p)) =
        μ.val (callRefVal embC caller mEnt mOut ret (.port p)) ∨ callTok st' = some (.port p))
    (hc : callTok st' ≠ some (.port .caller))
    (hme : callTok st' ≠ some (.port .mEnt))
    (hmo : callTok st' ≠ some (.port .mOut))
    (hr : callTok st' ≠ some (.port .ret)) :
    ∀ x, (∀ u : CallV, x ≠ embC u) → μ'.val x = μ.val x := by
  intro x hxC
  by_cases h1 : x = caller
  · subst h1; exact (hports .caller).resolve_right hc
  · by_cases h2 : x = mEnt
    · subst h2; exact (hports .mEnt).resolve_right hme
    · by_cases h3 : x = mOut
      · subst h3; exact (hports .mOut).resolve_right hmo
      · by_cases h4 : x = ret
        · subst h4; exact (hports .ret).resolve_right hr
        · exact hframe0 x hxC h1 h2 h3 h4

theorem rawCallDead_step {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (hdisj : ∀ (u : CallV) (r : Raw4V), embC u ≠ embR r)
    (h : RawCallDead Φ v kind slot embC embR caller ret valEnv μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (∃ valEnv', RawCallDead Φ v kind slot embC embR caller ret valEnv' μ' ∧
      ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → (∀ r, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  rcases h with ⟨hsafe, hsub⟩
  rcases hsub with ⟨st, hc, hph, hcs, ⟨u, htok⟩, hraw, hbits⟩ |
      ⟨st, hc, hph, hob, hp1 | ⟨hEnt, huOut, hsp⟩⟩ |
      ⟨st, hc, hph, hcs, ⟨u, htok⟩, hEnt, hOut, hsp, hob⟩ |
      ⟨st, hc, hph, hp2, hob⟩
  · -- DeadIdle
    rcases callAt_step_logic hembC hc htok hstep with
      ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
      ⟨rfl, _, hph_p1, hc', hu', hws, _, hoth⟩ | ⟨_, _, hbad, _, _, _, _, _, _⟩
    · have hp : callPhase st' = .deadInside := by
        rw [hph] at hph'; cases hp2 : callPhase st' <;> rw [hp2] at hph' <;> first | rfl | cases hph'
      have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
      have hcls := callTok_classify hc'.1; rw [hp] at hcls
      rcases hcls with h1 | h2 | h3 | ⟨u', htok'⟩
      · exact absurd h1 hno_cm.1
      · exact absurd h2 hno_cm.2
      · exfalso
        have hm := (List.all_eq_true.mp checkCallTokProps_eq_true) st' (List.mem_range.mpr hc'.1)
        simp only [Bool.and_eq_true, h3, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hm
        have := hm.1.2.symm.trans (hcs'.trans hcs); cases this
      · have hframe := rawCall_step_frame_not_ret hframe0 hports
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        refine Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x hC _ _ => hframe x hC),
          Or.inl ⟨st', hc', hp, hcs'.trans hcs, ⟨u', htok'⟩,
            raw4Rest_congr hraw (fun r => hframe _ (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)),
            allBitsRest_congr hbits (fun _ _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq)))⟩⟩,
          fun x hC _ _ => hframe x hC⟩
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
    · have hph' : callPhase (callCallP1Hint st) = .deadWaitP1 := by
        rcases hph_p1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hph] at h1; cases h1
        · exact h2
      have ⟨hp1, hob', hsafe', hframe⟩ := rawCall_enter_rawP1 hembR hdisj hraw hbits hsafe hu' hws hoth
      exact Or.inr ⟨valEnv, ⟨hsafe', Or.inr (Or.inl ⟨_, hc', hph', hob', Or.inl hp1⟩)⟩,
        fun x hC hR _ => hframe x (hC (.logic .E)) hR⟩
    · exfalso; rw [hph] at hbad; cases hbad
  · -- DeadWaitP1 (PortP1Active)
    rcases portP1Active_step hembR hp1 hstep with hd | ⟨hp1', hframe⟩ | ⟨_, hEnt', huOut', hsp', _, hframe⟩
    · exact Or.inl hd
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inl ⟨st, hc', hph, otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1)),
          Or.inl hp1'⟩)⟩, fun x _ hR hB => hframe x hR hB⟩
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inl ⟨st, hc', hph, otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1)),
          Or.inr ⟨hEnt', huOut', hsp'⟩⟩)⟩, fun x _ hR hB => hframe x hR hB⟩
  · -- DeadWaitP1 (AtOut)
    have ⟨hc2, htok2, hcs2, _, hph2, hOut', hframe⟩ := rawCall_step_atOut hembC hembR hc (Or.inr hph) huOut hstep
    have hinjR : Function.Injective embR := fun r1 r2 heq =>
      lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
    have hR_eq : ∀ r : Raw4V, r ≠ .out → μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) :=
      fun r hr => hframe _ (fun heq => hr (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
        (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
    have hsp' : BitSplit Φ v kind slot embR μ' := by
      rcases hsp with ⟨ha, hcR, hsr, hsl1, hk⟩
      refine ⟨by rw [hR_eq .a (by decide)]; exact ha, by rw [hR_eq .c (by decide)]; exact hcR,
        ⟨by rw [hR_eq (.sr .d) (by decide)]; exact hsr.1, by rw [hR_eq (.sr .b) (by decide)]; exact hsr.2⟩,
        ⟨by unfold bitSl1; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hsl1.1,
         by unfold bitSl1; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hsl1.2⟩, ?_⟩
      cases kind with
      | f01 =>
        exact ⟨by unfold bitRing; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hk.1,
          fun j h1 h2 h3 => by unfold bitRing; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hk.2 j h1 h2 h3⟩
      | f10 =>
        exact ⟨by unfold bitL0; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hk.1,
          fun j h1 h2 h3 => by unfold bitRing; rw [hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hk.2 j h1 h2 h3⟩
      | r0 => exact fun b h1 h2 => (hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))).trans (hk b h1 h2)
      | r1 => exact fun b h1 h2 => (hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))).trans (hk b h1 h2)
    exact Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x hC hR _ => hframe x (hR .out) hC),
      Or.inr (Or.inr (Or.inl ⟨_, hc2, hph2 hph, hcs2, ⟨.o0, htok2⟩,
        by rw [hR_eq .ent (by decide)]; exact hEnt, hOut', hsp',
        otherBitsRest_congr hob (fun _ _ _ => hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))⟩))⟩,
      fun x hC hR _ => hframe x (hR .out) hC⟩
  · -- DeadSplit
    rcases callAt_step_logic hembC hc htok hstep with
      ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
      ⟨_, hbad, _, _, _, _, _, _⟩ | ⟨_, _, hbad, _, _, _, _, _, _⟩
    · have hp : callPhase st' = .deadInside := by
        rw [hph] at hph'; cases hp2 : callPhase st' <;> rw [hp2] at hph' <;> first | rfl | cases hph'
      have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
      have hcls := callTok_classify hc'.1; rw [hp] at hcls
      rcases hcls with h1 | h2 | hme | ⟨u', htok'⟩
      · exact absurd h1 hno_cm.1
      · exact absurd h2 hno_cm.2
      · -- callTok st' = some (.port .mEnt) -> enter PortP2Active.
        have ⟨_, hph2, hc2, _, _⟩ := callAt_callP2 hc' hme
        have hph2' : callPhase (callCallP2Hint st') = .deadWaitP2 := by
          rcases hph2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [hp] at h1; cases h1
          · exact h2
        have hframe : ∀ x, x ≠ .inr (.inl (embR .ent)) → (∀ u, x ≠ .inr (.inl (embC u))) →
            μ'.val x = μ.val x := by
          intro x hxE hxC
          by_cases h1 : x = caller
          · subst h1; exact (hports .caller).resolve_right (by rw [hme]; intro h; cases h)
          · by_cases h3 : x = .inr (.inl (embR .out))
            · subst h3; exact (hports .mOut).resolve_right (by rw [hme]; intro h; cases h)
            · by_cases h4 : x = ret
              · subst h4; exact (hports .ret).resolve_right (by rw [hme]; intro h; cases h)
              · exact hframe0 x hxC h1 hxE h3 h4
        have hinjR : Function.Injective embR := fun r1 r2 heq =>
          lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
        have hR_eq : ∀ r : Raw4V, r ≠ .ent → μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) :=
          fun r hr => hframe _ (fun heq => hr (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
            (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
        have hB_eq : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')),
            μ'.val (.inr (.inr ⟨v', b⟩)) = μ.val (.inr (.inr ⟨v', b⟩)) := fun _ _ =>
          hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
        have hsp' : BitSplit Φ v kind slot embR μ' := by
          rcases hsp with ⟨ha, hcR, hsr, hsl1, hk⟩
          refine ⟨by rw [hR_eq .a (by decide)]; exact ha, by rw [hR_eq .c (by decide)]; exact hcR,
            ⟨by rw [hR_eq (.sr .d) (by decide)]; exact hsr.1, by rw [hR_eq (.sr .b) (by decide)]; exact hsr.2⟩,
            ⟨by unfold bitSl1; rw [hB_eq]; exact hsl1.1, by unfold bitSl1; rw [hB_eq]; exact hsl1.2⟩, ?_⟩
          cases kind with
          | f01 => exact ⟨by unfold bitRing; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
          | f10 => exact ⟨by unfold bitL0; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
          | r0 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
          | r1 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
        have hsafe' := otherPortsSafe_congr hsafe fun x hC hR _ => hframe x (hR .ent) hC
        have hu_ent : HTUniqueAt μ' (.inr (.inl (embR .ent))) := by
          have := hc'.2.2.2.2.2; rw [hme] at this; exact this
        have hp2 : PortP2Active Φ v kind slot embR (embC (.logic .O)) μ' :=
          ⟨by rw [hR_eq .out (by decide)]; exact hOut, hsp'.2.2.1, hsp'.2.2.2.1,
           otherPortsSafe_to_bitPortSafe hsafe', Or.inl ⟨hu_ent, hsp'⟩⟩
        exact Or.inr ⟨valEnv, ⟨hsafe', Or.inr (Or.inr (Or.inr ⟨_, hc2, hph2', hp2,
          otherBitsRest_congr hob (fun v' b _ => hB_eq v' b)⟩))⟩,
          fun x hC hR _ => hframe x (hR .ent) hC⟩
      · have hframe := rawCall_step_frame_not_ret hframe0 hports
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        refine Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x hC _ _ => hframe x hC),
          Or.inr (Or.inr (Or.inl ⟨st', hc', hp, hcs'.trans hcs, ⟨u', htok'⟩,
            by rw [hframe _ (fun u heq => hdisj u .ent (Sum.inl.inj (Sum.inr.inj heq)).symm)]; exact hEnt,
            by rw [hframe _ (fun u heq => hdisj u .out (Sum.inl.inj (Sum.inr.inj heq)).symm)]; exact hOut,
            bitSplit_congr hsp (fun r => hframe _ (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm))
              (fun _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))),
            otherBitsRest_congr hob (fun _ _ _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq)))⟩))⟩,
          fun x hC _ _ => hframe x hC⟩
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
    · exfalso; rw [hcs] at hbad; cases hbad
    · exfalso; rw [hph] at hbad; cases hbad
  · -- DeadWaitP2 (PortP2Active)
    rcases portP2Active_step hembR hp2 hstep with hd | ⟨hp2', hframe⟩ | ⟨huO, hraw', hbv', hframe⟩
    · exact Or.inl hd
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr ⟨valEnv, ⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inr (Or.inr ⟨st, hc', hph, hp2', otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1))⟩))⟩,
        fun x _ hR hB => hframe x hR hB⟩
    · have ⟨hc2, htok2, hcs2, _, hph2⟩ := callAt_retP2 hc (Or.inr hph) huO
        fun u huO' => hframe _ (fun heq => huO' (hembC.1 heq))
          (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
          (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      have hbits' : AllBitsRest Φ (Function.update valEnv v (portOutVal kind)) μ' := by
        intro v'
        by_cases hv : v' = v
        · subst hv; simp only [Function.update_self]; exact hbv'
        · simp only [Function.update_of_ne hv]
          exact otherBitsRest_congr hob (fun v'' b hv'' =>
            hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h))
              (fun _ h => Sum.noConfusion (Sum.inr.inj h))
              (fun _ h => hv'' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1)) v' hv
      exact Or.inr ⟨Function.update valEnv v (portOutVal kind),
        ⟨otherPortsSafe_congr hsafe (fun x hC hR hB => hframe x (hC (.logic .O)) hR hB),
         Or.inl ⟨_, hc2, hph2 hph, hcs2, ⟨.O, htok2⟩, hraw', hbits'⟩⟩,
        fun x hC hR hB => hframe x (hC (.logic .O)) hR hB⟩

theorem rawCallP1_step {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embC : CallV → LowerModV (lowerCompileProg Φ)}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {valEnv : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl (embR .ent))) (.inr (.inl (embR .out))) ret)
    (hembR : Raw4Embedded Φ v kind slot embR (embC (.logic .E)) (embC (.logic .O)))
    (hdisj : ∀ (u : CallV) (r : Raw4V), embC u ≠ embR r)
    (hret_ne_R : ∀ r : Raw4V, ret ≠ .inr (.inl (embR r)))
    (hret_ne_bit : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')), ret ≠ .inr (.inr ⟨v', b⟩))
    (h : RawCallP1 Φ v kind slot embC embR caller ret valEnv μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (RawCallP1 Φ v kind slot embC embR caller ret valEnv μ' ∧
      ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → (∀ r, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (∃ valEnv', RawCallDead Φ v kind slot embC embR caller ret valEnv' μ' ∧
      ∀ x, (∀ u, x ≠ .inr (.inl (embC u))) → (∀ r, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (PortSpec kind (valEnv v) (portOutVal kind) ∧
      (∃ st', CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
        (.inr (.inl (embR .out))) ret st' μ' ∧ callPhase st' = .liveReturned) ∧
      Raw4Rest embR μ' ∧
      AllBitsRest Φ (Function.update valEnv v (portOutVal kind)) μ' ∧
      HTUniqueAt μ' (μ.val ret) ∧
      μ'.val ret = .inr (.inl (embC (.logic .B))) ∧
      HTMatchedWants (lowerHT Φ) ret (μ.val ret) (.inr (.inl (embC (.logic .B)))) ∧
      (∀ x, x ≠ .inr (.inl (embC (.logic .B))) → x ≠ ret → x ≠ μ.val ret → μ'.val x = μ.val x) ∧
      HTUniqueAt μ (.inr (.inl (embC (.logic .B))))) := by
  rcases h with ⟨hsafe, hsub⟩
  rcases hsub with ⟨st, hc, hph, ⟨u, htok⟩, hraw, hbits⟩ |
      ⟨st, hc, hph, hob, hp1 | ⟨hspec, hEnt, huOut, hsp⟩⟩ |
      ⟨st, hc, hph, ⟨u, htok⟩, hspec, hEnt, hOut, hsp, hob⟩ |
      ⟨st, hc, hph, hspec, hp2, hob⟩ |
      ⟨st, hc, hph, ⟨u, htok⟩, hspec, hraw, hbits⟩
  · -- livePreP1
    have hcs : callCalleeStat st = .quiet := (callCalleeStat_of_live hc.1).1 hph
    rcases callAt_step_logic hembC hc htok hstep with
      ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
      ⟨rfl, _, hph_p1, hc', hu', hws, _, hoth⟩ | ⟨_, _, hbad, _, _, _, _, _, _⟩
    · have hph_cases : callPhase st' = .livePreP1 ∨ callPhase st' = .deadInside := by
        rw [hph] at hph'; cases hp2 : callPhase st' <;> rw [hp2] at hph' <;>
          first | exact Or.inl rfl | exact Or.inr rfl | cases hph'
      have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
      have hno_me : callTok st' ≠ some (.port .mEnt) := by
        intro hte
        have hm := (List.all_eq_true.mp checkCallTokProps_eq_true) st' (List.mem_range.mpr hc'.1)
        simp only [Bool.and_eq_true, hte, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hm
        have := hm.1.2.symm.trans (hcs'.trans hcs); cases this
      have htok_u : ∃ u', callTok st' = some (.logic u') := by
        have hcls := callTok_classify hc'.1
        rcases hph_cases with hp | hp <;> rw [hp] at hcls
        · rcases hcls with h1 | hu'
          · exact absurd h1 hno_cm.1
          · exact hu'
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact hu'
      rcases htok_u with ⟨u', htok'⟩
      have hframe := rawCall_step_frame_not_ret hframe0 hports
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
      have hsafe' := otherPortsSafe_congr hsafe fun x hC _ _ => hframe x hC
      have hraw' := raw4Rest_congr hraw fun r => hframe _ (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
      have hbits' := allBitsRest_congr hbits fun _ _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      rcases hph_cases with hp | hp
      · exact Or.inr (Or.inl ⟨⟨hsafe', Or.inl ⟨st', hc', hp, ⟨u', htok'⟩, hraw', hbits'⟩⟩, fun x hC _ _ => hframe x hC⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨valEnv, ⟨hsafe', Or.inl ⟨st', hc', hp, hcs'.trans hcs, ⟨u', htok'⟩, hraw', hbits'⟩⟩,
          fun x hC _ _ => hframe x hC⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
    · have hph' : callPhase (callCallP1Hint st) = .liveWaitP1 := by
        rcases hph_p1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rw [hph] at h1; cases h1
      have ⟨hp1, hob', hsafe', hframe⟩ := rawCall_enter_rawP1 hembR hdisj hraw hbits hsafe hu' hws hoth
      exact Or.inr (Or.inl ⟨⟨hsafe', Or.inr (Or.inl ⟨_, hc', hph', hob', Or.inl hp1⟩)⟩,
        fun x hC hR _ => hframe x (hC (.logic .E)) hR⟩)
    · exfalso; rw [hph] at hbad; cases hbad
  · -- liveWaitP1 (PortP1Active)
    rcases portP1Active_step hembR hp1 hstep with hd | ⟨hp1', hframe⟩ | ⟨hspec, hEnt', huOut', hsp', _, hframe⟩
    · exact Or.inl hd
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr (Or.inl ⟨⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inl ⟨st, hc', hph, otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1)),
          Or.inl hp1'⟩)⟩, fun x _ hR hB => hframe x hR hB⟩)
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr (Or.inl ⟨⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inl ⟨st, hc', hph, otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1)),
          Or.inr ⟨hspec, hEnt', huOut', hsp'⟩⟩)⟩, fun x _ hR hB => hframe x hR hB⟩)
  · -- liveWaitP1 (AtOut)
    have ⟨hc2, htok2, hcs2, hph2, _, hOut', hframe⟩ := rawCall_step_atOut hembC hembR hc (Or.inl hph) huOut hstep
    have hinjR : Function.Injective embR := fun r1 r2 heq =>
      lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
    have hR_eq : ∀ r : Raw4V, r ≠ .out → μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) :=
      fun r hr => hframe _ (fun heq => hr (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
        (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
    have hB_eq : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')),
        μ'.val (.inr (.inr ⟨v', b⟩)) = μ.val (.inr (.inr ⟨v', b⟩)) := fun _ _ =>
      hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
    have hsp' : BitSplit Φ v kind slot embR μ' := by
      rcases hsp with ⟨ha, hcR, hsr, hsl1, hk⟩
      refine ⟨by rw [hR_eq .a (by decide)]; exact ha, by rw [hR_eq .c (by decide)]; exact hcR,
        ⟨by rw [hR_eq (.sr .d) (by decide)]; exact hsr.1, by rw [hR_eq (.sr .b) (by decide)]; exact hsr.2⟩,
        ⟨by unfold bitSl1; rw [hB_eq]; exact hsl1.1, by unfold bitSl1; rw [hB_eq]; exact hsl1.2⟩, ?_⟩
      cases kind with
      | f01 => exact ⟨by unfold bitRing; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
      | f10 => exact ⟨by unfold bitL0; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
      | r0 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
      | r1 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
    have hsafe' := otherPortsSafe_congr hsafe fun x hC hR _ => hframe x (hR .out) hC
    have hEnt' : μ'.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) := by
      rw [hR_eq .ent (by decide)]; exact hEnt
    have hob' := otherBitsRest_congr hob fun v' b _ => hB_eq v' b
    rcases hph2 hph with hp | hp
    · exact Or.inr (Or.inl ⟨⟨hsafe', Or.inr (Or.inr (Or.inl ⟨_, hc2, hp, ⟨.o0, htok2⟩, hspec, hEnt', hOut', hsp', hob'⟩))⟩,
        fun x hC hR _ => hframe x (hR .out) hC⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨valEnv, ⟨hsafe', Or.inr (Or.inr (Or.inl ⟨_, hc2, hp, hcs2, ⟨.o0, htok2⟩, hEnt', hOut', hsp', hob'⟩))⟩,
        fun x hC hR _ => hframe x (hR .out) hC⟩))
  · -- livePreP2
    have hcs : callCalleeStat st = .returned := (callCalleeStat_of_live hc.1).2.1 hph
    rcases callAt_step_logic hembC hc htok hstep with
      ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
      ⟨_, hbad, _, _, _, _, _, _⟩ | ⟨_, _, hbad, _, _, _, _, _, _⟩
    · have hph_cases : callPhase st' = .livePreP2 ∨ callPhase st' = .deadInside := by
        rw [hph] at hph'; cases hp2 : callPhase st' <;> rw [hp2] at hph' <;>
          first | exact Or.inl rfl | exact Or.inr rfl | cases hph'
      have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
      have hcls := callTok_classify hc'.1
      have hsplit_tok : callTok st' = some (.port .mEnt) ∨ ∃ u', callTok st' = some (.logic u') := by
        rcases hph_cases with hp | hp <;> rw [hp] at hcls
        · rcases hcls with h1 | hme | hu'
          · exact absurd h1 hno_cm.2
          · exact Or.inl hme
          · exact Or.inr hu'
        · rcases hcls with h1 | h2 | hme | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact Or.inl hme
          · exact Or.inr hu'
      rcases hsplit_tok with hme | ⟨u', htok'⟩
      · -- callTok st' = some (.port .mEnt) -> callAt_callP2 -> PortP2Active.
        have ⟨_, hph2, hc2, _, _⟩ := callAt_callP2 hc' hme
        have hframe : ∀ x, x ≠ .inr (.inl (embR .ent)) → (∀ u, x ≠ .inr (.inl (embC u))) →
            μ'.val x = μ.val x := by
          intro x hxE hxC
          by_cases h1 : x = caller
          · subst h1; exact (hports .caller).resolve_right (by rw [hme]; intro h; cases h)
          · by_cases h3 : x = .inr (.inl (embR .out))
            · subst h3; exact (hports .mOut).resolve_right (by rw [hme]; intro h; cases h)
            · by_cases h4 : x = ret
              · subst h4; exact (hports .ret).resolve_right (by rw [hme]; intro h; cases h)
              · exact hframe0 x hxC h1 hxE h3 h4
        have hinjR : Function.Injective embR := fun r1 r2 heq =>
          lowerPortLookup_injective (lowerCompileProg Φ) v kind slot embR hembR.1 heq
        have hR_eq : ∀ r : Raw4V, r ≠ .ent → μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) :=
          fun r hr => hframe _ (fun heq => hr (hinjR (Sum.inl.inj (Sum.inr.inj heq))))
            (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
        have hB_eq : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')),
            μ'.val (.inr (.inr ⟨v', b⟩)) = μ.val (.inr (.inr ⟨v', b⟩)) := fun _ _ =>
          hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
        have hsp' : BitSplit Φ v kind slot embR μ' := by
          rcases hsp with ⟨ha, hcR, hsr, hsl1, hk⟩
          refine ⟨by rw [hR_eq .a (by decide)]; exact ha, by rw [hR_eq .c (by decide)]; exact hcR,
            ⟨by rw [hR_eq (.sr .d) (by decide)]; exact hsr.1, by rw [hR_eq (.sr .b) (by decide)]; exact hsr.2⟩,
            ⟨by unfold bitSl1; rw [hB_eq]; exact hsl1.1, by unfold bitSl1; rw [hB_eq]; exact hsl1.2⟩, ?_⟩
          cases kind with
          | f01 => exact ⟨by unfold bitRing; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
          | f10 => exact ⟨by unfold bitL0; rw [hB_eq]; exact hk.1, fun j h1 h2 h3 => by unfold bitRing; rw [hB_eq]; exact hk.2 j h1 h2 h3⟩
          | r0 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
          | r1 => exact fun b h1 h2 => (hB_eq v b).trans (hk b h1 h2)
        have hsafe' := otherPortsSafe_congr hsafe fun x hC hR _ => hframe x (hR .ent) hC
        have hu_ent : HTUniqueAt μ' (.inr (.inl (embR .ent))) := by
          have := hc'.2.2.2.2.2; rw [hme] at this; exact this
        have hp2 : PortP2Active Φ v kind slot embR (embC (.logic .O)) μ' :=
          ⟨by rw [hR_eq .out (by decide)]; exact hOut, hsp'.2.2.1, hsp'.2.2.2.1,
           otherPortsSafe_to_bitPortSafe hsafe', Or.inl ⟨hu_ent, hsp'⟩⟩
        have hob' := otherBitsRest_congr hob fun v' b _ => hB_eq v' b
        rcases hph2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨⟨hsafe', Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hc2, h2, hspec, hp2, hob'⟩)))⟩,
            fun x hC hR _ => hframe x (hR .ent) hC⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨valEnv, ⟨hsafe', Or.inr (Or.inr (Or.inr ⟨_, hc2, h2, hp2, hob'⟩))⟩,
            fun x hC hR _ => hframe x (hR .ent) hC⟩))
      · have hframe := rawCall_step_frame_not_ret hframe0 hports
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
          (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        have hsafe' := otherPortsSafe_congr hsafe fun x hC _ _ => hframe x hC
        have hEnt' : μ'.val (.inr (.inl (embR .ent))) = .inr (.inl (embC (.logic .E))) := by
          rw [hframe _ (fun u heq => hdisj u .ent (Sum.inl.inj (Sum.inr.inj heq)).symm)]; exact hEnt
        have hOut' : μ'.val (.inr (.inl (embR .out))) = .inr (.inl (embC (.logic .O))) := by
          rw [hframe _ (fun u heq => hdisj u .out (Sum.inl.inj (Sum.inr.inj heq)).symm)]; exact hOut
        have hsp' := bitSplit_congr hsp (fun r => hframe _ (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm))
          (fun _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq)))
        have hob' := otherBitsRest_congr hob fun _ _ _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
        rcases hph_cases with hp | hp
        · exact Or.inr (Or.inl ⟨⟨hsafe', Or.inr (Or.inr (Or.inl ⟨st', hc', hp, ⟨u', htok'⟩, hspec, hEnt', hOut', hsp', hob'⟩))⟩,
            fun x hC _ _ => hframe x hC⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨valEnv, ⟨hsafe', Or.inr (Or.inr (Or.inl ⟨st', hc', hp, hcs'.trans hcs, ⟨u', htok'⟩, hEnt', hOut', hsp', hob'⟩))⟩,
            fun x hC _ _ => hframe x hC⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
    · exfalso; rw [hcs] at hbad; cases hbad
    · exfalso; rw [hph] at hbad; cases hbad
  · -- liveWaitP2 (PortP2Active)
    rcases portP2Active_step hembR hp2 hstep with hd | ⟨hp2', hframe⟩ | ⟨huO, hraw', hbv', hframe⟩
    · exact Or.inl hd
    · have hc' : CallAt (fun u => .inr (.inl (embC u))) caller (.inr (.inl (embR .ent)))
          (.inr (.inl (embR .out))) ret st μ' :=
        callAt_congr hc (by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1)
          fun u => hframe _ (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
            (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      exact Or.inr (Or.inl ⟨⟨otherPortsSafe_congr hsafe (fun x _ hR hB => hframe x hR hB),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨st, hc', hph, hspec, hp2', otherBitsRest_congr hob (fun v' b hv' =>
          hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
            (fun _ heq => hv' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj heq))).1))⟩)))⟩,
        fun x _ hR hB => hframe x hR hB⟩)
    · have ⟨hc2, htok2, _, hph2, _⟩ := callAt_retP2 hc (Or.inl hph) huO
        fun u huO' => hframe _ (fun heq => huO' (hembC.1 heq))
          (fun r heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)))
          (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      have hbits' : AllBitsRest Φ (Function.update valEnv v (portOutVal kind)) μ' := by
        intro v'
        by_cases hv : v' = v
        · subst hv; simp only [Function.update_self]; exact hbv'
        · simp only [Function.update_of_ne hv]
          exact otherBitsRest_congr hob (fun v'' b hv'' =>
            hframe _ (fun h => Sum.noConfusion (Sum.inr.inj h))
              (fun _ h => Sum.noConfusion (Sum.inr.inj h))
              (fun _ h => hv'' (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1)) v' hv
      exact Or.inr (Or.inl ⟨⟨otherPortsSafe_congr hsafe (fun x hC hR hB => hframe x (hC (.logic .O)) hR hB),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hc2, hph2 hph, ⟨.O, htok2⟩, hspec, hraw', hbits'⟩)))⟩,
        fun x hC hR hB => hframe x (hC (.logic .O)) hR hB⟩)
  · -- livePostP2
    have hcs : callCalleeStat st = .quiet := (callCalleeStat_of_live hc.1).2.2 hph
    rcases callAt_step_logic hembC hc htok hstep with
      ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
      ⟨_, _, hbad, _, _, _, _, _⟩ | ⟨rfl, _, _, hph', hc', hu', hws, hmw, hoth⟩
    · have hph_cases : callPhase st' = .livePostP2 ∨ callPhase st' = .deadInside := by
        rw [hph] at hph'; cases hp2 : callPhase st' <;> rw [hp2] at hph' <;>
          first | exact Or.inl rfl | exact Or.inr rfl | cases hph'
      have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
      have hno_me : callTok st' ≠ some (.port .mEnt) := by
        intro hte
        have hm := (List.all_eq_true.mp checkCallTokProps_eq_true) st' (List.mem_range.mpr hc'.1)
        simp only [Bool.and_eq_true, hte, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hm
        have := hm.1.2.symm.trans (hcs'.trans hcs); cases this
      have htok_u : ∃ u', callTok st' = some (.logic u') := by
        have hcls := callTok_classify hc'.1
        rcases hph_cases with hp | hp <;> rw [hp] at hcls
        · exact hcls
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact hu'
      rcases htok_u with ⟨u', htok'⟩
      have hframe := rawCall_step_frame_not_ret hframe0 hports
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
      have hsafe' := otherPortsSafe_congr hsafe fun x hC _ _ => hframe x hC
      have hraw' := raw4Rest_congr hraw fun r => hframe _ (fun u heq => hdisj u r (Sum.inl.inj (Sum.inr.inj heq)).symm)
      have hbits' := allBitsRest_congr hbits fun _ _ => hframe _ (fun _ heq => Sum.noConfusion (Sum.inr.inj heq))
      rcases hph_cases with hp | hp
      · exact Or.inr (Or.inl ⟨⟨hsafe', Or.inr (Or.inr (Or.inr (Or.inr ⟨st', hc', hp, ⟨u', htok'⟩, hspec, hraw', hbits'⟩)))⟩,
          fun x hC _ _ => hframe x hC⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Function.update valEnv v (portOutVal kind),
          ⟨hsafe', Or.inl ⟨st', hc', hp, hcs'.trans hcs, ⟨u', htok'⟩, hraw', hbits'⟩⟩,
          fun x hC _ _ => hframe x hC⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.so s))), _, callEmbedded_so hembC, hso⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sg s))), _, callEmbedded_sg hembC, hsg⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨fun s => .inr (.inl (embC (.sr s))), _, callEmbedded_sr hembC, hsr⟩))
    · exfalso; rw [hph] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · -- Exit at B: B grabs ret.
      have huB : HTUniqueAt μ (.inr (.inl (embC (.logic .B)))) := by
        have := hc.2.2.2.2.2; rw [htok] at this; exact this
      have hraw' : Raw4Rest embR μ' := raw4Rest_congr hraw fun r =>
        hoth _ (fun heq => hdisj (.logic .B) r (Sum.inl.inj (Sum.inr.inj heq)).symm)
          (fun heq => hret_ne_R r heq.symm) (fun heq => by
            have h1 : μ.val (.inr (.inl (embR r))) = ret := by rw [heq, μ.prop]
            cases r with
            | ent => exact hret_ne_R .a (h1.symm.trans hraw.1)
            | a => exact hret_ne_R .ent (h1.symm.trans (by rw [← hraw.1, μ.prop]))
            | c => exact hret_ne_R .out (h1.symm.trans hraw.2.1)
            | out => exact hret_ne_R .c (h1.symm.trans (by rw [← hraw.2.1, μ.prop]))
            | sr s =>
              have hsd : μ.val (.inr (.inl (embR (.sr .d)))) = .inr (.inl (embR (.sr .a))) := hraw.2.2.1
              have hsb : μ.val (.inr (.inl (embR (.sr .b)))) = .inr (.inl (embR (.sr .c))) := hraw.2.2.2
              cases s with
              | d => exact hret_ne_R (.sr .a) (h1.symm.trans hsd)
              | a => exact hret_ne_R (.sr .d) (h1.symm.trans (by rw [← hsd, μ.prop]))
              | b => exact hret_ne_R (.sr .c) (h1.symm.trans hsb)
              | c => exact hret_ne_R (.sr .b) (h1.symm.trans (by rw [← hsb, μ.prop])))
      have hbits' : AllBitsRest Φ (Function.update valEnv v (portOutVal kind)) μ' :=
        allBitsRest_congr hbits fun v' b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun h => hret_ne_bit v' b h.symm) (fun h => by
            have h1 : μ.val (.inr (.inr ⟨v', b⟩)) = ret := by rw [h, μ.prop]
            rw [hbits v' b] at h1; exact hret_ne_bit v' _ h1.symm)
      exact Or.inr (Or.inr (Or.inr ⟨hspec, ⟨_, hc', hph'⟩, hraw', hbits', hu', hws, hmw, hoth, huB⟩))

/-! ### Section 2c: Generic `CallV` step lemmas (callee-agnostic) -/

theorem callV_enter {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty)
    (hu : HTUniqueAt μ caller)
    (hgrab : μ'.val (embC (.logic .A)) = caller)
    (hu' : HTUniqueAt μ' (μ.val (embC (.logic .A))))
    (hoth : ∀ x, x ≠ caller → x ≠ embC (.logic .A) → x ≠ μ.val (embC (.logic .A)) → μ'.val x = μ.val x) :
    let st2 := callIntHint (callEnterHint st) .A
    CallAt embC caller mEnt mOut ret st2 μ' ∧
    callTok st2 = some (.logic .x0) ∧
    callCalleeStat st2 = .quiet ∧
    (callPhase st = .idleClean → callPhase st2 = .livePreP1 ∨ callPhase st2 = .deadInside) ∧
    (callPhase st = .idleDirty → callPhase st2 = .deadInside) ∧
    (∀ x, x ≠ caller → (∀ u : CallV, x ≠ embC u) → μ'.val x = μ.val x) := by
  have ⟨hc1, htok1, hcs1, hph1⟩ := callAt_enter hc hph hu
  have hA_eq : μ.val (embC (.logic .A)) = embC (.logic .x0) := by
    have hb := callState_phase_basic hc.1
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl)
  have hmwA : HTMatchedWants (lowerHT Φ) (embC (.logic .A)) (μ.val (embC (.logic .A))) caller := by
    left; rw [callEmb_node hembC (.logic .A), hA_eq]; simp [callHTNode, HTNode.outs, optToList]
  have hsw : μ'.val caller = embC (.logic .A) := by rw [← hgrab, μ'.prop]
  have hmwu : μ'.val (μ.val (embC (.logic .A))) = μ.val (embC (.logic .A)) := (hu' _).mpr rfl
  have ⟨hc2, _, hcs2, hph2⟩ := callAt_step_int hembC hc1 htok1 (by decide) (by decide)
    hmwA hu' hsw hgrab hmwu hoth
  have htok2 : callTok (callIntHint (callEnterHint st) .A) = some (.logic .x0) :=
    callTok_after_enter hc1.1 htok1
  refine ⟨hc2, htok2, hcs2.trans hcs1, ?_, ?_, fun x h1 h2 => hoth x h1 (h2 (.logic .A)) (by rw [hA_eq]; exact h2 (.logic .x0))⟩
  · intro h1; have hp1 := hph1.1 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callEnterHint st) .A) <;> rw [hp2] at hph2 <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases hph2
  · intro h1; have hp1 := hph1.2 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callEnterHint st) .A) <;> rw [hp2] at hph2 <;>
      first | rfl | cases hph2

theorem callV_retP1 {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (hph : callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)
    (hu : HTUniqueAt μ mOut)
    (hgrab : μ'.val (embC (.logic .O)) = mOut)
    (hu' : HTUniqueAt μ' (μ.val (embC (.logic .O))))
    (hoth : ∀ x, x ≠ mOut → x ≠ embC (.logic .O) → x ≠ μ.val (embC (.logic .O)) → μ'.val x = μ.val x) :
    let st2 := callIntHint (callRetP1Hint st) .O
    CallAt embC caller mEnt mOut ret st2 μ' ∧
    callTok st2 = some (.logic .o0) ∧
    callCalleeStat st2 = .returned ∧
    (callPhase st = .liveWaitP1 → callPhase st2 = .livePreP2 ∨ callPhase st2 = .deadInside) ∧
    (callPhase st = .deadWaitP1 → callPhase st2 = .deadInside) ∧
    (∀ x, x ≠ mOut → (∀ u : CallV, x ≠ embC u) → μ'.val x = μ.val x) := by
  have ⟨hc1, htok1, hcs1, hph1⟩ := callAt_retP1 hc hph hu
  have hO_eq : μ.val (embC (.logic .O)) = embC (.logic .o0) := by
    have hb := callState_phase_basic hc.1
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .O, hb.2.2.2]; rfl)
  have hmwO : HTMatchedWants (lowerHT Φ) (embC (.logic .O)) (μ.val (embC (.logic .O))) mOut := by
    left; rw [callEmb_node hembC (.logic .O), hO_eq]; simp [callHTNode, HTNode.outs, optToList]
  have hsw : μ'.val mOut = embC (.logic .O) := by rw [← hgrab, μ'.prop]
  have hmwu : μ'.val (μ.val (embC (.logic .O))) = μ.val (embC (.logic .O)) := (hu' _).mpr rfl
  have ⟨hc2, _, hcs2, hph2⟩ := callAt_step_int hembC hc1 htok1 (by decide) (by decide)
    hmwO hu' hsw hgrab hmwu hoth
  have htok2 : callTok (callIntHint (callRetP1Hint st) .O) = some (.logic .o0) :=
    callTok_after_retP1 hc1.1 htok1
  refine ⟨hc2, htok2, hcs2.trans hcs1, ?_, ?_, fun x h1 h2 => hoth x h1 (h2 (.logic .O)) (by rw [hO_eq]; exact h2 (.logic .o0))⟩
  · intro h1; have hp1 := hph1.1 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callRetP1Hint st) .O) <;> rw [hp2] at hph2 <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases hph2
  · intro h1; have hp1 := hph1.2 h1; rw [hp1] at hph2
    cases hp2 : callPhase (callIntHint (callRetP1Hint st) .O) <;> rw [hp2] at hph2 <;>
      first | rfl | cases hph2

theorem callV_step_quiet {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)} {u : CallLogicV}
    (hembC : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (htok : callTok st = some (.logic u))
    (hcs : callCalleeStat st = .quiet)
    (hph_q : callPhase st = .livePreP1 ∨ callPhase st = .livePostP2 ∨
      callPhase st = .liveUnwind ∨ callPhase st = .deadInside)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (∃ st' u', CallAt embC caller mEnt mOut ret st' μ' ∧
      callTok st' = some (.logic u') ∧ callCalleeStat st' = .quiet ∧
      callIntPhaseOk (callPhase st) (callPhase st') = true ∧
      (∀ x, (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x)) ∨
    (callPhase st = .liveUnwind ∧
      (∃ st', CallAt embC caller mEnt mOut ret st' μ' ∧
        (callPhase st' = .idleClean ∨ callPhase st' = .idleDirty)) ∧
      HTUniqueAt μ' ret ∧
      (∀ x, x ≠ ret → (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x)) ∨
    ((callPhase st = .livePreP1 ∧ callPhase (callCallP1Hint st) = .liveWaitP1 ∨
      callPhase st = .deadInside ∧ callPhase (callCallP1Hint st) = .deadWaitP1) ∧
      CallAt embC caller mEnt mOut ret (callCallP1Hint st) μ' ∧
      HTUniqueAt μ (embC (.logic .E)) ∧
      HTUniqueAt μ' (μ.val mEnt) ∧ μ'.val mEnt = embC (.logic .E) ∧
      HTMatchedWants (lowerHT Φ) mEnt (μ.val mEnt) (embC (.logic .E)) ∧
      (∀ x, x ≠ embC (.logic .E) → x ≠ mEnt → x ≠ μ.val mEnt → μ'.val x = μ.val x)) ∨
    (callPhase st = .livePostP2 ∧ callPhase (callExitBHint st) = .liveReturned ∧
      CallAt embC caller mEnt mOut ret (callExitBHint st) μ' ∧
      HTUniqueAt μ (embC (.logic .B)) ∧
      HTUniqueAt μ' (μ.val ret) ∧ μ'.val ret = embC (.logic .B) ∧
      HTMatchedWants (lowerHT Φ) ret (μ.val ret) (embC (.logic .B)) ∧
      (∀ x, x ≠ embC (.logic .B) → x ≠ ret → x ≠ μ.val ret → μ'.val x = μ.val x)) := by
  rcases callAt_step_logic hembC hc htok hstep with
    ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
    ⟨rfl, _, hph_p1, hc', hu', hws, hmw, hoth⟩ | ⟨rfl, _, hph_p2, hph', hc', hu', hws, hmw, hoth⟩
  · have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
    have hno_me : callTok st' ≠ some (.port .mEnt) := by
      intro hte
      have hm := (List.all_eq_true.mp checkCallTokProps_eq_true) st' (List.mem_range.mpr hc'.1)
      simp only [Bool.and_eq_true, hte, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hm
      have := hm.1.2.symm.trans (hcs'.trans hcs); cases this
    have hcs'' : callCalleeStat st' = .quiet := hcs'.trans hcs
    have hret_or_u : (callPhase st = .liveUnwind ∧ callPhase st' = .liveUnwind ∧ callTok st' = some (.port .ret)) ∨
        ∃ u', callTok st' = some (.logic u') := by
      have hcls := callTok_classify hc'.1
      rcases hph_q with hp | hp | hp | hp <;> rw [hp] at hph'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · rcases hcls with h1 | hu'
          · exact absurd h1 hno_cm.1
          · exact Or.inr hu'
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact Or.inr hu'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · exact Or.inr hcls
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact Or.inr hu'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · rcases hcls with hret | hu'
          · exact Or.inl ⟨hp, rfl, hret⟩
          · exact Or.inr hu'
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact Or.inr hu'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · rcases hcls with h1 | h2 | h3 | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact absurd h3 hno_me
          · exact Or.inr hu'
    rcases hret_or_u with ⟨hp_u, _, hret⟩ | ⟨u', htok'⟩
    · have ⟨_, _, hph2, hc2, _, _⟩ := callAt_finishT4 hc' hret
      have hu_ret : HTUniqueAt μ' ret := by have := hc'.2.2.2.2.2; rw [hret] at this; exact this
      have hframe : ∀ x, x ≠ ret → (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x := by
        intro x hxr hxC
        by_cases h1 : x = caller
        · subst h1; exact (hports .caller).resolve_right hno_cm.1
        · by_cases h2 : x = mEnt
          · subst h2; exact (hports .mEnt).resolve_right hno_me
          · by_cases h3 : x = mOut
            · subst h3; exact (hports .mOut).resolve_right hno_cm.2
            · exact hframe0 x hxC h1 h2 h3 hxr
      exact Or.inr (Or.inr (Or.inl ⟨hp_u, ⟨_, hc2, hph2⟩, hu_ret, hframe⟩))
    · have hframe := rawCall_step_frame_not_ret hframe0 hports
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
      exact Or.inr (Or.inl ⟨st', u', hc', htok', hcs'', hph', hframe⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.so s), _, callEmbedded_so hembC, hso⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.sg s), _, callEmbedded_sg hembC, hsg⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.sr s), _, callEmbedded_sr hembC, hsr⟩))
  · have huE : HTUniqueAt μ (embC (.logic .E)) := by have := hc.2.2.2.2.2; rw [htok] at this; exact this
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hph_p1, hc', huE, hu', hws, hmw, hoth⟩)))
  · have huB : HTUniqueAt μ (embC (.logic .B)) := by have := hc.2.2.2.2.2; rw [htok] at this; exact this
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hph_p2, hph', hc', huB, hu', hws, hmw, hoth⟩)))

theorem callV_step_returned {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)} {u : CallLogicV}
    (hembC : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (htok : callTok st = some (.logic u))
    (hcs : callCalleeStat st = .returned)
    (hph_r : callPhase st = .livePreP2 ∨ callPhase st = .deadInside)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (∃ st' u', CallAt embC caller mEnt mOut ret st' μ' ∧
      callTok st' = some (.logic u') ∧ callCalleeStat st' = .returned ∧
      callIntPhaseOk (callPhase st) (callPhase st') = true ∧
      (∀ x, (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x)) ∨
    (∃ st2, CallAt embC caller mEnt mOut ret st2 μ' ∧
      ((callPhase st = .livePreP2 ∧ (callPhase st2 = .liveWaitP2 ∨ callPhase st2 = .deadWaitP2)) ∨
       (callPhase st = .deadInside ∧ callPhase st2 = .deadWaitP2)) ∧
      HTUniqueAt μ' mEnt ∧
      (∀ x, x ≠ mEnt → (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x)) := by
  rcases callAt_step_logic hembC hc htok hstep with
    ⟨st', hc', hcs', hph', hframe0, hports⟩ | hso | hsg | hsr |
    ⟨_, hbad, _, _, _, _, _, _⟩ | ⟨_, hbad, _, _, _, _, _, _, _⟩
  · have hno_cm := callAt_step_no_caller_mOut hembC hc htok hstep hc' hcs'
    have hcs'' : callCalleeStat st' = .returned := hcs'.trans hcs
    have hcls := callTok_classify hc'.1
    have hme_or_u : callTok st' = some (.port .mEnt) ∨ ∃ u', callTok st' = some (.logic u') := by
      rcases hph_r with hp | hp <;> rw [hp] at hph'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · rcases hcls with h1 | hme | hu'
          · exact absurd h1 hno_cm.2
          · exact Or.inl hme
          · exact Or.inr hu'
        · rcases hcls with h1 | h2 | hme | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact Or.inl hme
          · exact Or.inr hu'
      · cases hp2 : callPhase st' <;> rw [hp2] at hph' hcls <;> try cases hph'
        · rcases hcls with h1 | h2 | hme | hu'
          · exact absurd h1 hno_cm.1
          · exact absurd h2 hno_cm.2
          · exact Or.inl hme
          · exact Or.inr hu'
    rcases hme_or_u with hme | ⟨u', htok'⟩
    · have ⟨_, hph2, hc2, _, _⟩ := callAt_callP2 hc' hme
      have hu_me : HTUniqueAt μ' mEnt := by have := hc'.2.2.2.2.2; rw [hme] at this; exact this
      have hframe : ∀ x, x ≠ mEnt → (∀ v : CallV, x ≠ embC v) → μ'.val x = μ.val x := by
        intro x hxE hxC
        by_cases h1 : x = caller
        · subst h1; exact (hports .caller).resolve_right (by rw [hme]; intro h; cases h)
        · by_cases h3 : x = mOut
          · subst h3; exact (hports .mOut).resolve_right (by rw [hme]; intro h; cases h)
          · by_cases h4 : x = ret
            · subst h4; exact (hports .ret).resolve_right (by rw [hme]; intro h; cases h)
            · exact hframe0 x hxC h1 hxE h3 h4
      refine Or.inr (Or.inr ⟨_, hc2, ?_, hu_me, hframe⟩)
      rcases hph_r with hp | hp
      · rcases hph2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨hp, Or.inl h2⟩
        · exact Or.inl ⟨hp, Or.inr h2⟩
      · rcases hph2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hp, h1] at hph'; cases hph'
        · exact Or.inr ⟨hp, h2⟩
    · have hframe := rawCall_step_frame_not_ret hframe0 hports
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
        (by rw [htok']; intro h; cases h) (by rw [htok']; intro h; cases h)
      exact Or.inr (Or.inl ⟨st', u', hc', htok', hcs'', hph', hframe⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.so s), _, callEmbedded_so hembC, hso⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.sg s), _, callEmbedded_sg hembC, hsg⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun s => embC (.sr s), _, callEmbedded_sr hembC, hsr⟩))
  · exfalso; rw [hcs] at hbad; cases hbad
  · exfalso; rw [hcs] at hbad; cases hbad

/-! ### Section 3: `ModRun` (Phase 1, Phase 2, and Dead) by structural recursion on `Prog` -/

theorem callAt_idle_ent_wants {Φ : QBF} {embC : CallV → LowerCoreV Φ}
    {caller mEnt mOut ret : LowerCoreV Φ} {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hemb : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty) :
    HTMatchedWants (lowerHT Φ) (embC (.logic .A)) (μ.val (embC (.logic .A))) caller := by
  have hb := callState_phase_basic hc.1
  have hA : μ.val (embC (.logic .A)) = embC (.logic .x0) := by
    rcases hph with h | h <;> (rw [h] at hb; rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl)
  left; rw [callEmb_node hemb (.logic .A), hA]; simp [callHTNode, HTNode.outs, optToList]

theorem modIdle_ent_wants {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModIdle Φ M emb caller ret μ) :
    HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (LowerModV.ent M))))
      (μ.val (.inr (.inl (emb (LowerModV.ent M))))) caller := by
  cases M with
  | noop =>
    left; simp only [LowerModV.ent]; rw [hemb.node_eq NoopV.ent, h]
    simp [modHTNode, HTNode.outs, optToList]
  | fail =>
    left; simp only [LowerModV.ent]; rw [hemb.node_eq FailV.ent, h.1]
    simp [modHTNode, HTNode.outs, optToList]
  | port v k s =>
    rcases h.1 with ⟨st, hc, hph⟩
    exact callAt_idle_ent_wants (modEmbedded_port_call hemb) hc hph
  | seq2 m0 m1 =>
    rcases h.1 with ⟨st, hc, hph⟩
    exact callAt_idle_ent_wants (modEmbedded_seq2_call hemb) hc hph
  | choice m0 m1 =>
    left; simp only [LowerModV.ent]; rw [hemb.node_eq (.inl ChoiceV.ent), h.1]
    simp [modHTNode, HTNode.outs, optToList]
  | forallVar v s0 s1 body =>
    rcases h.2.2.1 .c1 with ⟨st, hc, hph⟩
    exact callAt_idle_ent_wants (modEmbedded_forall_call hemb .c1) hc hph

theorem callAt_idle_closed {Φ : QBF} {embC : CallV → LowerCoreV Φ}
    {caller mEnt mOut ret : LowerCoreV Φ} {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty) :
    ∀ u : CallV, ∃ u' : CallV, u' ≠ u ∧ μ.val (embC u) = embC u' := by
  have hchk : ∀ s < 162, callPhase s = .idleClean ∨ callPhase s = .idleDirty →
      ∀ x : CallLogicV, ∃ y : CallLogicV, y ≠ x ∧ callMate s x = .logic y := by
    have hall : (List.range 162).all (fun s =>
      if callPhase s == .idleClean || callPhase s == .idleDirty then
        allCallLogic.all (fun x => match callMate s x with | .logic y => y != x | .port _ => false)
      else true) = true := by decide
    intro s hs hp x
    have h1 := (List.all_eq_true.mp hall) s (List.mem_range.mpr hs)
    have hp' : (callPhase s == .idleClean || callPhase s == .idleDirty) = true := by
      rcases hp with h | h <;> simp [h]
    simp only [hp', ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 x (mem_allCallLogic x)
    cases hm : callMate s x with
    | port _ => rw [hm] at h2; cases h2
    | logic y => rw [hm] at h2; exact ⟨y, bne_iff_ne.mp h2, rfl⟩
  have hso1 : μ.val (embC (.so .d)) = embC (.so .a) := hc.2.2.1.1
  have hso2 : μ.val (embC (.so .b)) = embC (.so .c) := hc.2.2.1.2
  have hsg1 : μ.val (embC (.sg .d)) = embC (.sg .a) := hc.2.2.2.1.1
  have hsg2 : μ.val (embC (.sg .b)) = embC (.sg .c) := hc.2.2.2.1.2
  have hsr1 : μ.val (embC (.sr .d)) = embC (.sr .a) := hc.2.2.2.2.1.1
  have hsr2 : μ.val (embC (.sr .b)) = embC (.sr .c) := hc.2.2.2.2.1.2
  intro u
  cases u with
  | logic x =>
    rcases hchk st hc.1 hph x with ⟨y, hyx, hm⟩
    exact ⟨.logic y, fun h => hyx (CallV.logic.inj h), by rw [hc.2.1 x, hm]; rfl⟩
  | so s =>
    cases s with
    | d => exact ⟨.so .a, by decide, hso1⟩
    | a => exact ⟨.so .d, by decide, by rw [← hso1, μ.prop]⟩
    | b => exact ⟨.so .c, by decide, hso2⟩
    | c => exact ⟨.so .b, by decide, by rw [← hso2, μ.prop]⟩
  | sg s =>
    cases s with
    | d => exact ⟨.sg .a, by decide, hsg1⟩
    | a => exact ⟨.sg .d, by decide, by rw [← hsg1, μ.prop]⟩
    | b => exact ⟨.sg .c, by decide, hsg2⟩
    | c => exact ⟨.sg .b, by decide, by rw [← hsg2, μ.prop]⟩
  | sr s =>
    cases s with
    | d => exact ⟨.sr .a, by decide, hsr1⟩
    | a => exact ⟨.sr .d, by decide, by rw [← hsr1, μ.prop]⟩
    | b => exact ⟨.sr .c, by decide, hsr2⟩
    | c => exact ⟨.sr .b, by decide, by rw [← hsr2, μ.prop]⟩

theorem modIdle_closed {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModIdle Φ M emb caller ret μ) :
    ∀ u : LowerModV M, ∃ u' : LowerModV M, u' ≠ u ∧ μ.val (.inr (.inl (emb u))) = .inr (.inl (emb u')) := by
  induction M generalizing caller ret with
  | noop =>
    intro u; cases u with
    | ent => exact ⟨NoopV.out, (fun h => by cases h), h⟩
    | out => exact ⟨NoopV.ent, (fun h => by cases h), by rw [← h, μ.prop]⟩
  | fail =>
    have hsd : μ.val (.inr (.inl (emb (FailV.sink .d)))) = .inr (.inl (emb (FailV.sink .a))) := h.2.2.1
    have hsb : μ.val (.inr (.inl (emb (FailV.sink .b)))) = .inr (.inl (emb (FailV.sink .c))) := h.2.2.2
    intro u; cases u with
    | ent => exact ⟨FailV.inp, (fun h => by cases h), h.1⟩
    | inp => exact ⟨FailV.ent, (fun h => by cases h), by rw [← h.1, μ.prop]⟩
    | om => exact ⟨FailV.out, (fun h => by cases h), h.2.1⟩
    | out => exact ⟨FailV.om, (fun h => by cases h), by rw [← h.2.1, μ.prop]⟩
    | sink s =>
      cases s with
      | d => exact ⟨FailV.sink .a, (fun h => by cases h), hsd⟩
      | a => exact ⟨FailV.sink .d, (fun h => by cases h), by rw [← hsd, μ.prop]⟩
      | b => exact ⟨FailV.sink .c, (fun h => by cases h), hsb⟩
      | c => exact ⟨FailV.sink .b, (fun h => by cases h), by rw [← hsb, μ.prop]⟩
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, hraw⟩
    intro u; cases u with
    | inl c =>
      rcases callAt_idle_closed hc hph c with ⟨c', hc', heq⟩
      exact ⟨.inl c', (fun h => hc' (Sum.inl.inj h)), heq⟩
    | inr r =>
      cases r with
      | ent => exact ⟨.inr .a, (fun h => by cases h), hraw.1⟩
      | a => exact ⟨.inr .ent, (fun h => by cases h), by rw [← hraw.1, μ.prop]⟩
      | c => exact ⟨.inr .out, (fun h => by cases h), hraw.2.1⟩
      | out => exact ⟨.inr .c, (fun h => by cases h), by rw [← hraw.2.1, μ.prop]⟩
      | sr t =>
        have hsd : μ.val (.inr (.inl (emb (.inr (.sr .d))))) = .inr (.inl (emb (.inr (.sr .a)))) := hraw.2.2.1
        have hsb : μ.val (.inr (.inl (emb (.inr (.sr .b))))) = .inr (.inl (emb (.inr (.sr .c)))) := hraw.2.2.2
        cases t with
        | d => exact ⟨.inr (.sr .a), (fun h => by cases h), hsd⟩
        | a => exact ⟨.inr (.sr .d), (fun h => by cases h), by rw [← hsd, μ.prop]⟩
        | b => exact ⟨.inr (.sr .c), (fun h => by cases h), hsb⟩
        | c => exact ⟨.inr (.sr .b), (fun h => by cases h), by rw [← hsb, μ.prop]⟩
  | seq2 m0 m1 ih0 ih1 =>
    rcases h with ⟨⟨st, hc, hph⟩, hm0, hm1⟩
    intro u; rcases u with c | x | y
    · rcases callAt_idle_closed hc hph c with ⟨c', hc', heq⟩
      exact ⟨.inl c', (fun h => hc' (Sum.inl.inj h)), heq⟩
    · rcases ih0 (modEmbedded_seq2_left hemb) hm0 x with ⟨x', hx', heq⟩
      exact ⟨.inr (.inl x'), (fun h => hx' (Sum.inl.inj (Sum.inr.inj h))), heq⟩
    · rcases ih1 (modEmbedded_seq2_right hemb) hm1 y with ⟨y', hy', heq⟩
      exact ⟨.inr (.inr y'), (fun h => hy' (Sum.inr.inj (Sum.inr.inj h))), heq⟩
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨h1, h2, hm0, hm1⟩
    intro u; rcases u with ch | x | y
    · cases ch with
      | ent => exact ⟨.inl .inp, (fun h => by cases h), h1⟩
      | inp => exact ⟨.inl .ent, (fun h => by cases h), by rw [← h1, μ.prop]⟩
      | out => exact ⟨.inl .m, (fun h => by cases h), h2⟩
      | m => exact ⟨.inl .out, (fun h => by cases h), by rw [← h2, μ.prop]⟩
    · rcases ih0 (modEmbedded_choice_left hemb) hm0 x with ⟨x', hx', heq⟩
      exact ⟨.inr (.inl x'), (fun h => hx' (Sum.inl.inj (Sum.inr.inj h))), heq⟩
    · rcases ih1 (modEmbedded_choice_right hemb) hm1 y with ⟨y', hy', heq⟩
      exact ⟨.inr (.inr y'), (fun h => hy' (Sum.inr.inj (Sum.inr.inj h))), heq⟩
  | forallVar v s0 s1 body ih =>
    rcases h with ⟨hde, hbe, hcalls, hraws, hbody⟩
    intro u; rcases u with ctrl | ⟨idx, c⟩ | ⟨idx, r⟩ | x
    · cases ctrl with
      | de => exact ⟨.inl .di, (fun h => by cases h), hde⟩
      | di => exact ⟨.inl .de, (fun h => by cases h), by rw [← hde, μ.prop]⟩
      | be => exact ⟨.inl .bi, (fun h => by cases h), hbe⟩
      | bi => exact ⟨.inl .be, (fun h => by cases h), by rw [← hbe, μ.prop]⟩
    · rcases hcalls idx with ⟨st, hc, hph⟩
      rcases callAt_idle_closed hc hph c with ⟨c', hc', heq⟩
      exact ⟨.inr (.inl (idx, c')), (fun h => hc' (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), heq⟩
    · have hraw := hraws idx
      cases r with
      | ent => exact ⟨.inr (.inr (.inl (idx, .a))), (fun h => by cases h), hraw.1⟩
      | a => exact ⟨.inr (.inr (.inl (idx, .ent))), (fun h => by cases h), by rw [← hraw.1, μ.prop]⟩
      | c => exact ⟨.inr (.inr (.inl (idx, .out))), (fun h => by cases h), hraw.2.1⟩
      | out => exact ⟨.inr (.inr (.inl (idx, .c))), (fun h => by cases h), by rw [← hraw.2.1, μ.prop]⟩
      | sr t =>
        have hsd : μ.val (.inr (.inl (emb (.inr (.inr (.inl (idx, .sr .d))))))) = .inr (.inl (emb (.inr (.inr (.inl (idx, .sr .a)))))) := hraw.2.2.1
        have hsb : μ.val (.inr (.inl (emb (.inr (.inr (.inl (idx, .sr .b))))))) = .inr (.inl (emb (.inr (.inr (.inl (idx, .sr .c)))))) := hraw.2.2.2
        cases t with
        | d => exact ⟨.inr (.inr (.inl (idx, .sr .a))), (fun h => by cases h), hsd⟩
        | a => exact ⟨.inr (.inr (.inl (idx, .sr .d))), (fun h => by cases h), by rw [← hsd, μ.prop]⟩
        | b => exact ⟨.inr (.inr (.inl (idx, .sr .c))), (fun h => by cases h), hsb⟩
        | c => exact ⟨.inr (.inr (.inl (idx, .sr .b))), (fun h => by cases h), by rw [← hsb, μ.prop]⟩
    · rcases ih (modEmbedded_forall_body hemb) hbody x with ⟨x', hx', heq⟩
      exact ⟨.inr (.inr (.inr x')), (fun h => hx' (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))), heq⟩

theorem modIdle_ne_single {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret x : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModIdle Φ M emb caller ret μ) (hx : μ.val x = x) :
    ∀ u : LowerModV M, x ≠ .inr (.inl (emb u)) := by
  intro u heq; subst heq
  rcases modIdle_closed hemb h u with ⟨u', hu', hmu⟩
  exact hu' (hemb.inj (Sum.inl.inj (Sum.inr.inj (hmu.symm.trans hx))))

/-- Operating mode of `ModRun` on a module `M`. -/
inductive ModMode (n : ℕ) where
  | p1 (val0 : Fin n → Bool) (val : Fin n → Bool)
  | p2 (val : Fin n → Bool)
  | dead (val : Fin n → Bool)

/-- Helper: `CallAt` for `ForallCallIdx` inside `.forallVar`. -/
def ForallCallAt {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (idx : ForallCallIdx) (st : ℕ) (μ : Matching (LowerCoreV Φ)) : Prop :=
  let p := forallCallPorts emb caller ret idx
  CallAt (fun u => .inr (.inl (emb (.inr (.inl (idx, u)))))) p.1 p.2.1 p.2.2.1 p.2.2.2 st μ

/-- Helper: `ForallSub` (ctrl + cb + p0 + p1 + raw p0/p1 + body) completely idle. -/
def ForallSubIdle {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
  μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
  (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
  (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
  (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
  Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
  Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
  ModIdle Φ body (fun u => emb (.inr (.inr (.inr u))))
    (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
    (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ

/-- Helper: `ForallSub` split after `c1` (`which = false`) or `c3` (`which = true`) P1. -/
def ForallSubSplit {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (which : Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (emb (.inl .de)))) =
    .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) ∧
  μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
  μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
  μ.val (.inr (.inl (emb (.inl .bi)))) =
    .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) ∧
  (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
  (∃ st, ForallCallAt emb caller ret .p0 st μ ∧
    if which then (callPhase st = .idleClean ∨ callPhase st = .idleDirty) else callPhase st = .liveReturned) ∧
  (∃ st, ForallCallAt emb caller ret .p1 st μ ∧
    if which then callPhase st = .liveReturned else (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
  Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
  Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
  ModIdle Φ body (fun u => emb (.inr (.inr (.inr u))))
    (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
    (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ

/-- Full active invariant for a module `M` (Phase 1, Phase 2, or Dead), by structural recursion on `M`. -/
def ModRun (Φ : QBF) : ∀ (M : Prog Φ.qprefix.length),
    (LowerModV M → LowerModV (lowerCompileProg Φ)) →
    LowerCoreV Φ → LowerCoreV Φ →
    ModMode Φ.qprefix.length → Matching (LowerCoreV Φ) → Prop
  | .noop, emb, caller, ret, mode, μ =>
      match mode with
      | .p1 val0 val =>
          val = val0 ∧ AllBitsRest Φ val μ ∧
          μ.val (.inr (.inl (emb NoopV.ent))) = caller ∧
          HTUniqueAt μ (.inr (.inl (emb NoopV.out)))
      | .p2 val =>
          AllBitsRest Φ val μ ∧
          HTUniqueAt μ (.inr (.inl (emb NoopV.ent))) ∧
          μ.val (.inr (.inl (emb NoopV.out))) = ret
      | .dead _ => False
  | .fail, emb, caller, _, mode, μ =>
      match mode with
      | .p1 _ val =>
          AllBitsRest Φ val μ ∧
          μ.val (.inr (.inl (emb FailV.ent))) = caller ∧
          HTUniqueAt μ (.inr (.inl (emb FailV.inp))) ∧
          μ.val (.inr (.inl (emb FailV.om))) = .inr (.inl (emb FailV.out)) ∧
          SinkAtRest (fun s => .inr (.inl (emb (FailV.sink s)))) μ
      | .p2 _ => False
      | .dead _ => False
  | .port v k s, emb, caller, ret, mode, μ =>
      match mode with
      | .p1 val0 val =>
          val = val0 ∧ RawCallP1 Φ v k s (fun u => emb (.inl u)) (fun r => emb (.inr r)) caller ret val0 μ
      | .p2 val =>
          RawCallP2 Φ v k s (fun u => emb (.inl u)) (fun r => emb (.inr r)) caller ret val μ
      | .dead val =>
          RawCallDead Φ v k s (fun u => emb (.inl u)) (fun r => emb (.inr r)) caller ret val μ
  | .choice m0 m1, emb, caller, ret, mode, μ =>
      let emb0 : LowerModV m0 → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inl x))
      let emb1 : LowerModV m1 → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr x))
      let chInp : LowerCoreV Φ := .inr (.inl (emb (.inl .inp)))
      let chOut : LowerCoreV Φ := .inr (.inl (emb (.inl .out)))
      match mode with
      | .p1 val0 val =>
          (val = val0 ∧ AllBitsRest Φ val μ ∧
            μ.val (.inr (.inl (emb (.inl .ent)))) = caller ∧
            HTUniqueAt μ chInp ∧
            μ.val chOut = .inr (.inl (emb (.inl .m))) ∧
            ModIdle Φ m0 emb0 chInp chOut μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
          (μ.val (.inr (.inl (emb (.inl .ent)))) = caller ∧
            μ.val chOut = .inr (.inl (emb (.inl .m))) ∧
            ModRun Φ m0 emb0 chInp chOut (.p1 val0 val) μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
          (μ.val (.inr (.inl (emb (.inl .ent)))) = caller ∧
            μ.val chOut = .inr (.inl (emb (.inl .m))) ∧
            ModIdle Φ m0 emb0 chInp chOut μ ∧ ModRun Φ m1 emb1 chInp chOut (.p1 val0 val) μ) ∨
          (AllBitsRest Φ val μ ∧
            μ.val (.inr (.inl (emb (.inl .ent)))) = caller ∧
            HTUniqueAt μ (.inr (.inl (emb (.inl .m)))) ∧
            ((LowerModSound m0 val0 val ∧ ModSplit Φ m0 emb0 chInp chOut μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
             (LowerModSound m1 val0 val ∧ ModIdle Φ m0 emb0 chInp chOut μ ∧ ModSplit Φ m1 emb1 chInp chOut μ)))
      | .p2 val =>
          (AllBitsRest Φ val μ ∧
            HTUniqueAt μ (.inr (.inl (emb (.inl .ent)))) ∧
            μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
            ((ModSplit Φ m0 emb0 chInp chOut μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
             (ModIdle Φ m0 emb0 chInp chOut μ ∧ ModSplit Φ m1 emb1 chInp chOut μ))) ∨
          (μ.val (.inr (.inl (emb (.inl .ent)))) = chInp ∧
            μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
            ModRun Φ m0 emb0 chInp chOut (.p2 val) μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
          (μ.val (.inr (.inl (emb (.inl .ent)))) = chInp ∧
            μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
            ModIdle Φ m0 emb0 chInp chOut μ ∧ ModRun Φ m1 emb1 chInp chOut (.p2 val) μ) ∨
          (AllBitsRest Φ val μ ∧
            μ.val (.inr (.inl (emb (.inl .ent)))) = chInp ∧
            μ.val (.inr (.inl (emb (.inl .m)))) = ret ∧
            HTUniqueAt μ chOut ∧
            ModIdle Φ m0 emb0 chInp chOut μ ∧ ModIdle Φ m1 emb1 chInp chOut μ)
      | .dead val =>
          (ModRun Φ m0 emb0 chInp chOut (.dead val) μ ∧ ModIdle Φ m1 emb1 chInp chOut μ) ∨
          (ModIdle Φ m0 emb0 chInp chOut μ ∧ ModRun Φ m1 emb1 chInp chOut (.dead val) μ)
  | .seq2 m0 m1, emb, caller, ret, mode, μ =>
      let embC : CallV → LowerCoreV Φ := fun u => .inr (.inl (emb (.inl u)))
      let emb0 : LowerModV m0 → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inl x))
      let emb1 : LowerModV m1 → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr x))
      let m0E : LowerCoreV Φ := .inr (.inl (emb0 (LowerModV.ent m0)))
      let m0O : LowerCoreV Φ := .inr (.inl (emb0 (LowerModV.out m0)))
      let m1E : LowerCoreV Φ := .inr (.inl (emb1 (LowerModV.ent m1)))
      let cE : LowerCoreV Φ := embC (.logic .E)
      let cO : LowerCoreV Φ := embC (.logic .O)
      let cB : LowerCoreV Φ := embC (.logic .B)
      match mode with
      | .p1 val0 val =>
          (val = val0 ∧ AllBitsRest Φ val μ ∧
            (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
              callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧ ModIdle Φ m1 emb1 cB ret μ) ∨
          ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧ callPhase st = .liveWaitP1) ∧
            ModRun Φ m0 emb0 cE cO (.p1 val0 val) μ ∧ ModIdle Φ m1 emb1 cB ret μ) ∨
          (LowerModSound m0 val0 val ∧ AllBitsRest Φ val μ ∧
            (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
              callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
            ModSplit Φ m0 emb0 cE cO μ ∧ ModIdle Φ m1 emb1 cB ret μ) ∨
          (LowerModSound m0 val0 val ∧
            (∃ st, CallAt embC caller m0E m0O m1E st μ ∧ callPhase st = .liveWaitP2) ∧
            ModRun Φ m0 emb0 cE cO (.p2 val) μ ∧ ModIdle Φ m1 emb1 cB ret μ) ∨
          (LowerModSound m0 val0 val ∧ AllBitsRest Φ val μ ∧
            (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
              callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧ ModIdle Φ m1 emb1 cB ret μ) ∨
          ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧ callPhase st = .liveReturned) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧
            ∃ val1, LowerModSound m0 val0 val1 ∧ ModRun Φ m1 emb1 cB ret (.p1 val1 val) μ)
      | .p2 val =>
          (AllBitsRest Φ val μ ∧
            (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
              callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧ ModSplit Φ m1 emb1 cB ret μ) ∨
          ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧
              (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧ ModRun Φ m1 emb1 cB ret (.p2 val) μ)
      | .dead val =>
          ((ModIdle Φ m1 emb1 cB ret μ ∨ ModSplit Φ m1 emb1 cB ret μ) ∧
            ((AllBitsRest Φ val μ ∧
              (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
                callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧ callTok st = some (.logic u)) ∧
              ModIdle Φ m0 emb0 cE cO μ) ∨
             ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧ callPhase st = .deadWaitP1) ∧
              ∃ val0', ModRun Φ m0 emb0 cE cO (.p1 val0' val) μ) ∨
             (AllBitsRest Φ val μ ∧
              (∃ st u, CallAt embC caller m0E m0O m1E st μ ∧
                callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧ callTok st = some (.logic u)) ∧
              ModSplit Φ m0 emb0 cE cO μ) ∨
             ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧ callPhase st = .deadWaitP2) ∧
              ModRun Φ m0 emb0 cE cO (.p2 val) μ) ∨
             ModRun Φ m0 emb0 cE cO (.dead val) μ)) ∨
          ((∃ st, CallAt embC caller m0E m0O m1E st μ ∧
              (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
            ModIdle Φ m0 emb0 cE cO μ ∧ ModRun Φ m1 emb1 cB ret (.dead val) μ)
  | .forallVar v s0 s1 body, emb, caller, ret, mode, μ =>
      let embB : LowerModV body → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr (.inr x)))
      let cbE : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))
      let cbO : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))
      let subP1 (which : Bool) (v0 v1 : Fin Φ.qprefix.length → Bool) : Prop :=
        -- P1 inside `ForallSub` for `c1` (which = false) or `c3` (which = true)
        (let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
         μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (cIdx, .logic .E))))) ∧
         ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .di)))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
            ModIdle Φ body embB cbE cbO μ) ∨
          -- Running cb (P1 of body)
          (μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
            ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
              ModIdle Φ body embB cbE cbO μ) ∨
             ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP1) ∧
              ModRun Φ body embB cbE cbO (.p1 v0 v1) μ) ∨
             (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
              ModSplit Φ body embB cbE cbO μ) ∨
             (LowerModSound body v0 v1 ∧
              (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP2) ∧
              ModRun Φ body embB cbE cbO (.p2 v1) μ) ∨
             (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
              ModIdle Φ body embB cbE cbO μ))) ∨
          -- After cb returned to be, bi is single -> branches to p0 or p1
          (LowerModSound body v0 v1 ∧
            μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
            ModIdle Φ body embB cbE cbO μ ∧
            ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .bi)))) ∧
              (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
             (RawCallP1 Φ v .r0 s0 (fun u => emb (.inr (.inl (.p0, u)))) (fun r => emb (.inr (.inr (.inl (.p0, r)))))
                (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) v1 μ ∧
              (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
             (RawCallP1 Φ v .r1 s1 (fun u => emb (.inr (.inl (.p1, u)))) (fun r => emb (.inr (.inr (.inl (.p1, r)))))
                (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) v1 μ ∧
              (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ)))))
      let subP2 (which : Bool) (v1 : Fin Φ.qprefix.length → Bool) : Prop :=
        -- P2 inside `ForallSub` unwinding `de → di → cb → be → bi → p0/p1`
        (let pIdx := if which then ForallCallIdx.p1 else ForallCallIdx.p0
         let oIdx := if which then ForallCallIdx.p0 else ForallCallIdx.p1
         let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
         ModIdle Φ body embB cbE cbO μ ∧
         (∃ st, ForallCallAt emb caller ret oIdx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
         Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p0 else .p1, r))))) μ ∧
         ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .de)))) ∧
            μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
            (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (AllBitsRest Φ v1 μ ∧
            μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
            (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
            (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (AllBitsRest Φ v1 μ ∧
            μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            HTUniqueAt μ (.inr (.inl (emb (.inl .be)))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            RawCallP2 Φ v (if which then .r1 else .r0) (if which then s1 else s0)
              (fun u => emb (.inr (.inl (pIdx, u))))
              (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r)))))
              (.inr (.inl (emb (.inl .bi))))
              (.inr (.inl (emb (.inr (.inl (cIdx, .logic .O)))))) v1 μ)))
      match mode with
      | .p1 val0 val =>
          -- Stage 1: c1 active (c2, c3, c4 idle; p2, p3 rest)
          ((∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
           ((val = val0 ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
             ForallSubIdle emb caller ret μ) ∨
            ((∃ st, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveWaitP1) ∧ subP1 false val0 val) ∨
            (LowerModSound body val0 val ∧ val v = false ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
             ForallSubSplit emb caller ret false μ) ∨
            (LowerModSound body val0 val ∧ val v = false ∧
             (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveWaitP2) ∧ subP2 false val) ∨
            (LowerModSound body val0 val ∧ val v = false ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
             ForallSubIdle emb caller ret μ))) ∨
          -- Stage 2: c2 active (c1 returned; c3, c4 idle; p3 rest; sub idle)
          (LowerModSound body val0 val ∧ val v = false ∧
           (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveReturned) ∧
           (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
           ForallSubIdle emb caller ret μ ∧
           RawCallP1 Φ v .f01 0 (fun u => emb (.inr (.inl (.c2, u)))) (fun r => emb (.inr (.inr (.inl (.p2, r)))))
             (.inr (.inl (emb (.inr (.inl (.c1, .logic .B))))))
             (.inr (.inl (emb (.inr (.inl (.c3, .logic .A)))))) val μ) ∨
          -- Stage 3: c3 active (c1, c2 returned; c4 idle; p2, p3 rest)
          (∃ a1, LowerModSound body val0 a1 ∧ a1 v = false ∧
           (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveReturned) ∧
           (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ callPhase st = .liveReturned) ∧
           (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
           ((val = Function.update a1 v true ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
             ForallSubIdle emb caller ret μ) ∨
            ((∃ st, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveWaitP1) ∧
             subP1 true (Function.update a1 v true) val) ∨
            (LowerModSound body (Function.update a1 v true) val ∧ val v = true ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
             ForallSubSplit emb caller ret true μ) ∨
            (LowerModSound body (Function.update a1 v true) val ∧ val v = true ∧
             (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveWaitP2) ∧ subP2 true val) ∨
            (LowerModSound body (Function.update a1 v true) val ∧ val v = true ∧ AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
             ForallSubIdle emb caller ret μ))) ∨
          -- Stage 4: c4 active (c1, c2, c3 returned; p2 rest; sub idle)
          (∃ a1, LowerModSound body val0 a1 ∧ a1 v = false ∧
           LowerModSound body (Function.update a1 v true) val ∧ val v = true ∧
           (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveReturned) ∧
           (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ callPhase st = .liveReturned) ∧
           (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveReturned) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
           ForallSubIdle emb caller ret μ ∧
           RawCallP1 Φ v .f10 0 (fun u => emb (.inr (.inl (.c4, u)))) (fun r => emb (.inr (.inr (.inl (.p3, r)))))
             (.inr (.inl (emb (.inr (.inl (.c3, .logic .B)))))) ret val μ)
      | .p2 val =>
          ForallSubIdle emb caller ret μ ∧
          ((AllBitsRest Φ val μ ∧
            (∃ st u, ForallCallAt emb caller ret .c1 st μ ∧ callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
            (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ callPhase st = .liveReturned) ∧
            (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveReturned) ∧
            (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ) ∨
           ((∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveReturned) ∧
            (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
            RawCallP2 Φ v .f01 0 (fun u => emb (.inr (.inl (.c2, u)))) (fun r => emb (.inr (.inr (.inl (.p2, r)))))
              (.inr (.inl (emb (.inr (.inl (.c1, .logic .B))))))
              (.inr (.inl (emb (.inr (.inl (.c3, .logic .A)))))) val μ) ∨
           (AllBitsRest Φ val μ ∧
            (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st u, ForallCallAt emb caller ret .c3 st μ ∧ callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
            (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ) ∨
           ((∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
            RawCallP2 Φ v .f10 0 (fun u => emb (.inr (.inl (.c4, u)))) (fun r => emb (.inr (.inr (.inl (.p3, r)))))
              (.inr (.inl (emb (.inr (.inl (.c3, .logic .B)))))) ret val μ))
      | .dead val =>
          -- c2 dead
          ((∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
           ForallSubIdle emb caller ret μ ∧
           RawCallDead Φ v .f01 0 (fun u => emb (.inr (.inl (.c2, u)))) (fun r => emb (.inr (.inr (.inl (.p2, r)))))
             (.inr (.inl (emb (.inr (.inl (.c1, .logic .B))))))
             (.inr (.inl (emb (.inr (.inl (.c3, .logic .A)))))) val μ) ∨
          -- c4 dead
          ((∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
           ForallSubIdle emb caller ret μ ∧
           RawCallDead Φ v .f10 0 (fun u => emb (.inr (.inl (.c4, u)))) (fun r => emb (.inr (.inr (.inl (.p3, r)))))
             (.inr (.inl (emb (.inr (.inl (.c3, .logic .B)))))) ret val μ) ∨
          -- c1 or c3 dead (with the other 3 outer calls idle/returned, p2/p3 rest)
          (∃ which : Bool,
           let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
           let oIdx := if which then ForallCallIdx.c1 else ForallCallIdx.c3
           (∃ st, ForallCallAt emb caller ret oIdx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           (∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ ∧
           Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ ∧
           ((AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧ callTok st = some (.logic u)) ∧
             ForallSubIdle emb caller ret μ) ∨
            ((∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadWaitP1) ∧ ∃ v0', subP1 which v0' val) ∨
            (AllBitsRest Φ val μ ∧
             (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧ callTok st = some (.logic u)) ∧
             ForallSubSplit emb caller ret which μ) ∨
            ((∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadWaitP2) ∧ subP2 which val) ∨
            -- Dead inside cb / body / p0 / p1 (sub-dead)
            ((∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
             (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
             Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
             Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
             ((AllBitsRest Φ val μ ∧
               (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧ callTok st = some (.logic u)) ∧
               ModIdle Φ body embB cbE cbO μ) ∨
              ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadWaitP1) ∧ ∃ v0', ModRun Φ body embB cbE cbO (.p1 v0' val) μ) ∨
              (AllBitsRest Φ val μ ∧
               (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧ callTok st = some (.logic u)) ∧
               ModSplit Φ body embB cbE cbO μ) ∨
              ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadWaitP2) ∧ ModRun Φ body embB cbE cbO (.p2 val) μ) ∨
              ModRun Φ body embB cbE cbO (.dead val) μ)) ∨
            ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
             ModIdle Φ body embB cbE cbO μ ∧
             (((∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
               Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
               RawCallDead Φ v .r0 s0 (fun u => emb (.inr (.inl (.p0, u)))) (fun r => emb (.inr (.inr (.inl (.p0, r)))))
                 (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) val μ) ∨
              ((∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
               Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
               RawCallDead Φ v .r1 s1 (fun u => emb (.inr (.inl (.p1, u)))) (fun r => emb (.inr (.inr (.inl (.p1, r)))))
                 (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) val μ)))))

/-- Helper: `ForallCallAt` congruence when `callTok st = none`. -/
theorem forallCallAt_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {idx : ForallCallIdx} {st : ℕ} {μ μ' : Matching (LowerCoreV Φ)}
    (h : ForallCallAt emb caller ret idx st μ)
    (htok : callTok st = none)
    (heq : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (idx, u)))))) =
      μ.val (.inr (.inl (emb (.inr (.inl (idx, u))))))) :
    ForallCallAt emb caller ret idx st μ' := by
  unfold ForallCallAt at h ⊢
  exact callAt_congr h htok heq



/-- Helper: `callTok st = none` whenever `callPhase st` is idle or returned. -/
theorem callTok_none_of_idle_or_ret {st : ℕ} (hs : st < 162)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :
    callTok st = none := by
  have hb := callState_phase_basic hs
  rcases hph with h | h | h <;> rw [h] at hb <;> exact hb.1

/-- Helper: `ForallSubIdle` congruence. -/
theorem forallSubIdle_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (h : ForallSubIdle emb caller ret μ)
    (hctrl : ∀ c : ForallCtrlV, μ'.val (.inr (.inl (emb (.inl c)))) = μ.val (.inr (.inl (emb (.inl c)))))
    (hcb : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))))
    (hp0c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))))
    (hp1c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))))
    (hp0r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))))
    (hp1r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))))
    (hbody : ∀ x : LowerModV body, μ'.val (.inr (.inl (emb (.inr (.inr (.inr x)))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inr x))))))) :
    ForallSubIdle emb caller ret μ' := by
  rcases h with ⟨hde, hbe, ⟨s1, hc1, hp1⟩, ⟨s2, hc2, hp2⟩, ⟨s3, hc3, hp3⟩, hr0, hr1, hb⟩
  refine ⟨by rw [hctrl .de]; exact hde, by rw [hctrl .be]; exact hbe,
    ⟨s1, forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hcb, hp1⟩,
    ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hp0c, hp2⟩,
    ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (by rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hp1c, hp3⟩,
    raw4Rest_congr hr0 hp0r, raw4Rest_congr hr1 hp1r, modIdle_congr hb hbody⟩

/-- Helper: `ForallSubSplit` congruence. -/
theorem forallSubSplit_congr {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (h : ForallSubSplit emb caller ret which μ)
    (hctrl : ∀ c : ForallCtrlV, μ'.val (.inr (.inl (emb (.inl c)))) = μ.val (.inr (.inl (emb (.inl c)))))
    (hcb : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))))
    (hp0c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))))
    (hp1c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))))
    (hp0r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))))
    (hp1r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))))
    (hbody : ∀ x : LowerModV body, μ'.val (.inr (.inl (emb (.inr (.inr (.inr x)))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inr x))))))) :
    ForallSubSplit emb caller ret which μ' := by
  rcases h with ⟨hde, hdi, hbe, hbi, ⟨s1, hc1, hp1⟩, ⟨s2, hc2, hp2⟩, ⟨s3, hc3, hp3⟩, hr0, hr1, hb⟩
  refine ⟨by rw [hctrl .de]; exact hde, by rw [hctrl .di]; exact hdi,
    by rw [hctrl .be]; exact hbe, by rw [hctrl .bi]; exact hbi,
    ⟨s1, forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (Or.inr (Or.inr hp1))) hcb, hp1⟩,
    ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by cases which <;> simp at hp2 ⊢; exact Or.inr (Or.inr hp2); rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hp0c, hp2⟩,
    ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (by cases which <;> simp at hp3 ⊢; rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr hp3))) hp1c, hp3⟩,
    raw4Rest_congr hr0 hp0r, raw4Rest_congr hr1 hp1r, modIdle_congr hb hbody⟩

/-- Helper: resolve `c` from `lowerPortCore Φ v k s .c = some c` and `lowerPortLookup M v k s = some f`. -/
private theorem portCore_eq_of_lookup {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)} {caller ret : LowerCoreV Φ}
    (hemb : ModEmbedded Φ M emb caller ret)
    {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ} {f : Raw4V → LowerModV M} {c : LowerCoreV Φ}
    (hl : lowerPortLookup M v k s = some f)
    (hpc : lowerPortCore Φ v k s .c = some c) :
    c = .inr (.inl (emb (f .c))) := by
  unfold lowerPortCore at hpc
  rw [hemb.port_up v k s f hl] at hpc
  simp only [Option.map_some, Option.some.injEq] at hpc
  exact hpc.symm

/-- `OuterPortsSafe` for `.port v k s` directly yields `OtherPortsSafe` for that port. -/
theorem outerPortsSafe_port_to_other {Φ : QBF} {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ}
    {emb : LowerModV (.port v k s) → LowerModV (lowerCompileProg Φ)} {μ : Matching (LowerCoreV Φ)}
    (h : OuterPortsSafe Φ emb μ) :
    OtherPortsSafe Φ v k s (fun u => emb (.inl u)) (fun r => emb (.inr r)) μ := by
  intro k' s' c hpc hne
  have hnone : (lowerPortLookup (.port v k s) v k' s').isNone = true := by
    simp only [lowerPortLookup]
    split_ifs with hcond
    · exfalso
      rcases hne with hne | hne
      · exact hne hcond.2.1.symm
      · exact hne hcond.2.2.symm
    · rfl
  rcases h v k' s' c hpc hnone with
    ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, hcm, hne1, hcne, hdisj, hsafe, hdisjM⟩
  exact ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, hcm, hne1, hcne, hdisj, hsafe,
    fun u => hdisjM (.inl u), fun r => hdisjM (.inr r)⟩

/-- Restrict `OuterPortsSafe` from `.seq2 m0 m1` to `m0` when `m1` is `ModIdle` or `ModSplit`. -/
theorem outerPortsSafe_seq2_left {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.seq2 m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hm1 : ModIdle Φ m1 (fun y => emb (.inr (.inr y))) (.inr (.inl (emb (.inl (.logic .B))))) ret μ ∨
           ModSplit Φ m1 (fun y => emb (.inr (.inr y))) (.inr (.inl (emb (.inl (.logic .B))))) ret μ) :
    OuterPortsSafe Φ (M := m0) (fun x => emb (.inr (.inl x))) μ := by
  intro v k s c hpc hnone
  cases hl : lowerPortLookup (.seq2 m0 m1) v k s with
  | none =>
    rcases houter v k s c hpc (by simp [hl]) with
      ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe, hdisjM⟩
    exact ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe,
      fun x => hdisjM (.inr (.inl x))⟩
  | some f =>
    simp only [lowerPortLookup] at hl
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at hl
    cases hl1 : lowerPortLookup m1 v k s with
    | none => rw [hl1] at hl; cases hl
    | some f1 =>
      have hemb1 := modEmbedded_seq2_right hemb
      have hc_eq := portCore_eq_of_lookup hemb1 hl1 hpc
      have hps : PortSafeIn Φ (fun y => emb (.inr (.inr y))) c μ := by
        rw [hc_eq]
        rcases hm1 with h1 | h1
        · exact modIdle_portSafeIn hemb1 h1 hl1
        · exact modSplit_portSafeIn hemb1 h1 hl1
      exact portSafeIn_to_outer hps (fun x y heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))

/-- Restrict `OuterPortsSafe` from `.seq2 m0 m1` to `m1` when `m0` is `ModIdle` or `ModSplit`. -/
theorem outerPortsSafe_seq2_right {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.seq2 m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hm0 : ModIdle Φ m0 (fun x => emb (.inr (.inl x)))
             (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) μ ∨
           ModSplit Φ m0 (fun x => emb (.inr (.inl x)))
             (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) μ) :
    OuterPortsSafe Φ (M := m1) (fun y => emb (.inr (.inr y))) μ := by
  intro v k s c hpc hnone
  cases hl : lowerPortLookup (.seq2 m0 m1) v k s with
  | none =>
    rcases houter v k s c hpc (by simp [hl]) with
      ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe, hdisjM⟩
    exact ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe,
      fun y => hdisjM (.inr (.inr y))⟩
  | some f =>
    simp only [lowerPortLookup] at hl
    rw [Option.isNone_iff_eq_none] at hnone
    cases hl0 : lowerPortLookup m0 v k s with
    | none => rw [hl0, hnone] at hl; simp at hl
    | some f0 =>
      have hemb0 := modEmbedded_seq2_left hemb
      have hc_eq := portCore_eq_of_lookup hemb0 hl0 hpc
      have hps : PortSafeIn Φ (fun x => emb (.inr (.inl x))) c μ := by
        rw [hc_eq]
        rcases hm0 with h0 | h0
        · exact modIdle_portSafeIn hemb0 h0 hl0
        · exact modSplit_portSafeIn hemb0 h0 hl0
      exact portSafeIn_to_outer hps (fun y x heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))

/-- Restrict `OuterPortsSafe` from `.choice m0 m1` to `m0` when `m1` is `ModIdle` or `ModSplit`. -/
theorem outerPortsSafe_choice_left {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.choice m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.choice m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hm1 : ModIdle Φ m1 (fun y => emb (.inr (.inr y)))
             (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∨
           ModSplit Φ m1 (fun y => emb (.inr (.inr y)))
             (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ) :
    OuterPortsSafe Φ (M := m0) (fun x => emb (.inr (.inl x))) μ := by
  intro v k s c hpc hnone
  cases hl : lowerPortLookup (.choice m0 m1) v k s with
  | none =>
    rcases houter v k s c hpc (by simp [hl]) with
      ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe, hdisjM⟩
    exact ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe,
      fun x => hdisjM (.inr (.inl x))⟩
  | some f =>
    simp only [lowerPortLookup] at hl
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at hl
    cases hl1 : lowerPortLookup m1 v k s with
    | none => rw [hl1] at hl; cases hl
    | some f1 =>
      have hemb1 := modEmbedded_choice_right hemb
      have hc_eq := portCore_eq_of_lookup hemb1 hl1 hpc
      have hps : PortSafeIn Φ (fun y => emb (.inr (.inr y))) c μ := by
        rw [hc_eq]
        rcases hm1 with h1 | h1
        · exact modIdle_portSafeIn hemb1 h1 hl1
        · exact modSplit_portSafeIn hemb1 h1 hl1
      exact portSafeIn_to_outer hps (fun x y heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))

/-- Restrict `OuterPortsSafe` from `.choice m0 m1` to `m1` when `m0` is `ModIdle` or `ModSplit`. -/
theorem outerPortsSafe_choice_right {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.choice m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.choice m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hm0 : ModIdle Φ m0 (fun x => emb (.inr (.inl x)))
             (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ ∨
           ModSplit Φ m0 (fun x => emb (.inr (.inl x)))
             (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ) :
    OuterPortsSafe Φ (M := m1) (fun y => emb (.inr (.inr y))) μ := by
  intro v k s c hpc hnone
  cases hl : lowerPortLookup (.choice m0 m1) v k s with
  | none =>
    rcases houter v k s c hpc (by simp [hl]) with
      ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe, hdisjM⟩
    exact ⟨embC, caller', ret', mEnt, mOut, cMod, rfl, hembC, houts, hcm, hne, hcne, hdisj, hsafe,
      fun y => hdisjM (.inr (.inr y))⟩
  | some f =>
    simp only [lowerPortLookup] at hl
    rw [Option.isNone_iff_eq_none] at hnone
    cases hl0 : lowerPortLookup m0 v k s with
    | none => rw [hl0, hnone] at hl; simp at hl
    | some f0 =>
      have hemb0 := modEmbedded_choice_left hemb
      have hc_eq := portCore_eq_of_lookup hemb0 hl0 hpc
      have hps : PortSafeIn Φ (fun x => emb (.inr (.inl x))) c μ := by
        rw [hc_eq]
        rcases hm0 with h0 | h0
        · exact modIdle_portSafeIn hemb0 h0 hl0
        · exact modSplit_portSafeIn hemb0 h0 hl0
      exact portSafeIn_to_outer hps (fun y x heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)))

/-- Map each `ForallRawIdx` to its wrapping `ForallCallIdx`. -/
def forallRawToCall : ForallRawIdx → ForallCallIdx
  | .p0 => .p0 | .p1 => .p1 | .p2 => .c2 | .p3 => .c4

/-- Helper: build a `PortSafeIn` witness for a `ForallRawIdx` port inside `.forallVar` when its
    wrapping `CallV` is idle or returned and its `Raw4V` is at rest. -/
theorem forallRawPort_safe {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (ridx : ForallRawIdx)
    (hc : ∃ st, ForallCallAt emb caller ret (forallRawToCall ridx) st μ ∧
      (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hraw : Raw4Rest (fun r => emb (.inr (.inr (.inl (ridx, r))))) μ) :
    ∃ (embC : CallV → LowerModV (lowerCompileProg Φ))
      (caller' ret' : LowerCoreV Φ)
      (mEnt mOut cMod : LowerModV (lowerCompileProg Φ)),
      .inr (.inl (emb (.inr (.inr (.inl (ridx, .c)))))) = (.inr (.inl cMod) : LowerCoreV Φ) ∧
      CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
        caller' (.inr (.inl mEnt)) (.inr (.inl mOut)) ret' ∧
      ((lowerHT Φ).node (.inr (.inl mOut))).outs = [.inr (.inl (embC (.logic .O)))] ∧
      μ.val (.inr (.inl cMod)) = .inr (.inl mOut) ∧
      cMod ≠ mOut ∧
      (∀ u : CallV, cMod ≠ embC u) ∧
      (∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
        (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
        lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → embC u ≠ f' r) ∧
      CallO0Safe (fun u => .inr (.inl (embC u))) μ ∧
      cMod = emb (.inr (.inr (.inl (ridx, .c)))) ∧
      mOut = emb (.inr (.inr (.inl (ridx, .out)))) ∧
      (∀ u : CallV, embC u = emb (.inr (.inl (forallRawToCall ridx, u)))) := by
  rcases hc with ⟨st, hca, hph⟩
  have hhemb : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (.inr (.inl (forallRawToCall ridx, u))))))
      (forallCallPorts emb caller ret (forallRawToCall ridx)).1
      (.inr (.inl (emb (.inr (.inr (.inl (ridx, .ent)))))))
      (.inr (.inl (emb (.inr (.inr (.inl (ridx, .out)))))))
      (forallCallPorts emb caller ret (forallRawToCall ridx)).2.2.2 := by
    cases ridx <;> exact modEmbedded_forall_call hemb _
  have hsafe : CallO0Safe (fun u => .inr (.inl (emb (.inr (.inl (forallRawToCall ridx, u)))))) μ := by
    cases ridx <;> exact callAt_o0Safe (modEmbedded_forall_call hemb _) hca hph
  have houts : ((lowerHT Φ).node (.inr (.inl (emb (.inr (.inr (.inl (ridx, .out)))))))).outs =
      [.inr (.inl (emb (.inr (.inl (forallRawToCall ridx, .logic .O)))))] := by
    cases ridx <;> (rw [hemb.node_eq (.inr (.inr (.inl (_, .out))))]; rfl)
  exact ⟨fun u => emb (.inr (.inl (forallRawToCall ridx, u))),
    (forallCallPorts emb caller ret (forallRawToCall ridx)).1,
    (forallCallPorts emb caller ret (forallRawToCall ridx)).2.2.2,
    emb (.inr (.inr (.inl (ridx, .ent)))),
    emb (.inr (.inr (.inl (ridx, .out)))),
    emb (.inr (.inr (.inl (ridx, .c)))),
    rfl, hhemb, houts, hraw.2.1,
    fun heq => Raw4V.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj heq))))).2,
    fun u heq => Sum.noConfusion (Sum.inr.inj (hemb.inj heq)),
    fun _ _ _ _ r u hf' => modEmbedded_forall_call_disj hemb r (forallRawToCall ridx) u hf',
    hsafe, rfl, rfl, fun _ => rfl⟩

/-- Restrict `OuterPortsSafe` from `.forallVar` to `body` when all 4 forall ports are safe. -/
theorem outerPortsSafe_forall_body {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hports : ∀ ridx : ForallRawIdx,
      (∃ st, ForallCallAt emb caller ret (forallRawToCall ridx) st μ ∧
        (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
      Raw4Rest (fun r => emb (.inr (.inr (.inl (ridx, r))))) μ) :
    OuterPortsSafe Φ (M := body) (fun x => emb (.inr (.inr (.inr x)))) μ := by
  intro v' k' s' c hpc hnone
  cases hl : lowerPortLookup (.forallVar v s0 s1 body) v' k' s' with
  | none =>
    rcases houter v' k' s' c hpc (by simp [hl]) with
      ⟨embC, c', r', mE, mO, cM, rfl, h2, h3, h4, h5, h6, h7, h8, hdisjM⟩
    exact ⟨embC, c', r', mE, mO, cM, rfl, h2, h3, h4, h5, h6, h7, h8, fun x => hdisjM (.inr (.inr (.inr x)))⟩
  | some f =>
    have hc_eq := portCore_eq_of_lookup hemb hl hpc
    simp only [lowerPortLookup] at hl
    split_ifs at hl with h0 h1 h2 h3
    · cases hl
      rcases forallRawPort_safe hemb .p0 (hports .p0).1 (hports .p0).2 with
        ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8', hcM, hmO, heC⟩
      exact ⟨embC, c', r', mE, mO, cM, hc_eq.trans h1', h2', h3', h4', h5', h6', h7', h8', fun x =>
        ⟨hcM ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         hmO ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         fun u => heC u ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩⟩
    · cases hl
      rcases forallRawPort_safe hemb .p1 (hports .p1).1 (hports .p1).2 with
        ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8', hcM, hmO, heC⟩
      exact ⟨embC, c', r', mE, mO, cM, hc_eq.trans h1', h2', h3', h4', h5', h6', h7', h8', fun x =>
        ⟨hcM ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         hmO ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         fun u => heC u ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩⟩
    · cases hl
      rcases forallRawPort_safe hemb .p2 (hports .p2).1 (hports .p2).2 with
        ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8', hcM, hmO, heC⟩
      exact ⟨embC, c', r', mE, mO, cM, hc_eq.trans h1', h2', h3', h4', h5', h6', h7', h8', fun x =>
        ⟨hcM ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         hmO ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         fun u => heC u ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩⟩
    · cases hl
      rcases forallRawPort_safe hemb .p3 (hports .p3).1 (hports .p3).2 with
        ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8', hcM, hmO, heC⟩
      exact ⟨embC, c', r', mE, mO, cM, hc_eq.trans h1', h2', h3', h4', h5', h6', h7', h8', fun x =>
        ⟨hcM ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         hmO ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
         fun u => heC u ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩⟩
    · rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hl; cases hl

/-- Build `OtherPortsSafe` for one `ForallRawIdx` port inside `.forallVar` when `body` is idle
    and the other 3 `ForallRawIdx` ports are safe. -/
theorem outerPortsSafe_forall_port {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hbody : ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
      (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ)
    (ridx : ForallRawIdx)
    (hoth : ∀ ridx' : ForallRawIdx, ridx' ≠ ridx →
      (∃ st, ForallCallAt emb caller ret (forallRawToCall ridx') st μ ∧
        (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
      Raw4Rest (fun r => emb (.inr (.inr (.inl (ridx', r))))) μ) :
    let ks : PortKind × ℕ := match ridx with
      | .p0 => (.r0, s0) | .p1 => (.r1, s1) | .p2 => (.f01, 0) | .p3 => (.f10, 0)
    OtherPortsSafe Φ v ks.1 ks.2
      (fun u => emb (.inr (.inl (forallRawToCall ridx, u))))
      (fun r => emb (.inr (.inr (.inl (ridx, r))))) μ := by
  intro ks k' s' c hpc hne
  have hcall_inj : ∀ r1 r2 : ForallRawIdx, forallRawToCall r1 = forallRawToCall r2 → r1 = r2 := by
    intro r1 r2 h; cases r1 <;> cases r2 <;> simp [forallRawToCall] at h ⊢
  cases hl : lowerPortLookup (.forallVar v s0 s1 body) v k' s' with
  | none =>
    rcases houter v k' s' c hpc (by simp [hl]) with
      ⟨embC, c', r', mE, mO, cM, rfl, h2, h3, h4, h5, h6, h7, h8, hdisjM⟩
    exact ⟨embC, c', r', mE, mO, cM, rfl, h2, h3, h4, h5, h6, h7, h8,
      fun u => hdisjM (.inr (.inl (forallRawToCall ridx, u))),
      fun r => hdisjM (.inr (.inr (.inl (ridx, r))))⟩
  | some f =>
    have hc_eq := portCore_eq_of_lookup hemb hl hpc
    simp only [lowerPortLookup] at hl
    have use_other (ridx' : ForallRawIdx) (hne' : ridx' ≠ ridx)
        (hf : f = fun r => .inr (.inr (.inl (ridx', r)))) :
        ∃ (embC' : CallV → LowerModV (lowerCompileProg Φ))
          (caller' ret' : LowerCoreV Φ)
          (mEnt' mOut' cMod' : LowerModV (lowerCompileProg Φ)),
          c = .inr (.inl cMod') ∧
          CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC' u)))
            caller' (.inr (.inl mEnt')) (.inr (.inl mOut')) ret' ∧
          ((lowerHT Φ).node (.inr (.inl mOut'))).outs = [.inr (.inl (embC' (.logic .O)))] ∧
          μ.val (.inr (.inl cMod')) = .inr (.inl mOut') ∧
          cMod' ≠ mOut' ∧
          (∀ u : CallV, cMod' ≠ embC' u) ∧
          (∀ (v'' : Fin Φ.qprefix.length) (k'' : PortKind) (s'' : ℕ)
            (f'' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
            lowerPortLookup (lowerCompileProg Φ) v'' k'' s'' = some f'' → embC' u ≠ f'' r) ∧
          CallO0Safe (fun u => .inr (.inl (embC' u))) μ ∧
          (∀ u : CallV, emb (.inr (.inl (forallRawToCall ridx, u))) ≠ cMod' ∧
            emb (.inr (.inl (forallRawToCall ridx, u))) ≠ mOut' ∧
            ∀ u' : CallV, emb (.inr (.inl (forallRawToCall ridx, u))) ≠ embC' u') ∧
          (∀ r : Raw4V, emb (.inr (.inr (.inl (ridx, r)))) ≠ cMod' ∧
            emb (.inr (.inr (.inl (ridx, r)))) ≠ mOut' ∧
            ∀ u' : CallV, emb (.inr (.inr (.inl (ridx, r)))) ≠ embC' u') := by
      rcases forallRawPort_safe hemb ridx' (hoth ridx' hne').1 (hoth ridx' hne').2 with
        ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8', hcM, hmO, heC⟩
      refine ⟨embC, c', r', mE, mO, cM, by rw [hc_eq, hf]; exact h1', h2', h3', h4', h5', h6', h7', h8',
        fun u => ⟨hcM ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h)),
                  hmO ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h)),
                  fun u' => heC u' ▸ fun h => hne' (hcall_inj ridx' ridx (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj h)))).1.symm)⟩,
        fun r => ⟨hcM ▸ fun h => hne' (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj h))))).1.symm,
                  hmO ▸ fun h => hne' (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj h))))).1.symm,
                  fun u' => heC u' ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩⟩
    split_ifs at hl with h0 h1 h2 h3
    · cases hl
      have hne0 : ForallRawIdx.p0 ≠ ridx := by
        intro heq; subst heq; rcases hne with hne | hne
        · exact hne h0.2.1
        · exact hne h0.2.2
      exact use_other .p0 hne0 rfl
    · cases hl
      have hne1 : ForallRawIdx.p1 ≠ ridx := by
        intro heq; subst heq; rcases hne with hne | hne
        · exact hne h1.2.1
        · exact hne h1.2.2
      exact use_other .p1 hne1 rfl
    · cases hl
      have hne2 : ForallRawIdx.p2 ≠ ridx := by
        intro heq; subst heq; rcases hne with hne | hne
        · exact hne h2.2.1
        · exact hne h2.2.2
      exact use_other .p2 hne2 rfl
    · cases hl
      have hne3 : ForallRawIdx.p3 ≠ ridx := by
        intro heq; subst heq; rcases hne with hne | hne
        · exact hne h3.2.1
        · exact hne h3.2.2
      exact use_other .p3 hne3 rfl
    · cases hlb : lowerPortLookup body v k' s' with
      | none => rw [hlb] at hl; cases hl
      | some fb =>
        rw [hlb] at hl; cases hl
        have hembB := modEmbedded_forall_body hemb
        have hps : PortSafeIn Φ (fun x => emb (.inr (.inr (.inr x)))) c μ := by
          rw [hc_eq]; exact modIdle_portSafeIn hembB hbody hlb
        rcases hps with ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8',
          ⟨xc, hxc⟩, ⟨xo, hxo⟩, hxu⟩
        exact ⟨embC, c', r', mE, mO, cM, h1', h2', h3', h4', h5', h6', h7', h8',
          fun u => ⟨hxc ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h)),
                    hxo ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h)),
                    fun u' => let ⟨xu, hxu'⟩ := hxu u'; hxu' ▸ fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))⟩,
          fun r => ⟨hxc ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
                    hxo ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h))),
                    fun u' => let ⟨xu, hxu'⟩ := hxu u'; hxu' ▸ fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj h)))⟩⟩

/-- Enter an idle module `M` from its uniquely-single `caller`, producing `ModRun` (`.p1` or `.dead`)
    plus an exact frame outside `{caller} ∪ emb`. -/
theorem modRun_enter {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val0 : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (hidle : ModIdle Φ M emb caller ret μ)
    (hbits : AllBitsRest Φ val0 μ)
    (houter : OuterPortsSafe Φ emb μ)
    (hu : HTUniqueAt μ caller)
    (hgrab : μ'.val (.inr (.inl (emb (LowerModV.ent M)))) = caller)
    (hu' : HTUniqueAt μ' (μ.val (.inr (.inl (emb (LowerModV.ent M))))))
    (hoth : ∀ x, x ≠ caller → x ≠ .inr (.inl (emb (LowerModV.ent M))) →
      x ≠ μ.val (.inr (.inl (emb (LowerModV.ent M)))) → μ'.val x = μ.val x) :
    (ModRun Φ M emb caller ret (.p1 val0 val0) μ' ∨
     ModRun Φ M emb caller ret (.dead val0) μ') ∧
    (∀ x, x ≠ caller → (∀ u : LowerModV M, x ≠ .inr (.inl (emb u))) → μ'.val x = μ.val x) := by
  have hcl := modIdle_closed hemb hidle (LowerModV.ent M)
  rcases hcl with ⟨u', hu'ne, hmate⟩
  have hframe : ∀ x, x ≠ caller → (∀ u : LowerModV M, x ≠ .inr (.inl (emb u))) → μ'.val x = μ.val x :=
    fun x h1 h2 => hoth x h1 (h2 (LowerModV.ent M)) (by rw [hmate]; exact h2 u')
  have hcaller_ne_bit : ∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)),
      (.inr (.inr ⟨v, b⟩) : LowerCoreV Φ) ≠ caller := by
    intro v b hcb
    have hself : μ.val (.inr (.inr ⟨v, b⟩)) = .inr (.inr ⟨v, b⟩) := by rw [hcb]; exact (hu _).mpr rfl
    rw [hbits v b] at hself
    have hbp := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hself))
    have hbp' : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) (val0 v) b = b := eq_of_heq hbp.2
    have hL := lowerBitLen_ge_six Φ v
    cases b with
    | l0 => cases hval : val0 v <;> simp [bitPartner, hval] at hbp'
    | l1 => cases hval : val0 v <;> simp [bitPartner, hval] at hbp'
    | sl1 s => cases s <;> simp [bitPartner, sinkPartner] at hbp'
    | ring i =>
      have hi : i.val < lowerBitLen Φ v := i.isLt
      cases hval : val0 v <;> simp only [bitPartner, bitRingPartner, hval, Bool.false_eq_true, ↓reduceIte] at hbp' <;>
        split_ifs at hbp' <;>
        first
        | exact BitV.noConfusion hbp'
        | (have h1 := congrArg Fin.val (BitV.ring.inj hbp'); simp only at h1; omega)
  have hbits'' : AllBitsRest Φ val0 μ' :=
    allBitsRest_congr hbits (fun v b => hframe _ (hcaller_ne_bit v b) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
  refine ⟨?_, hframe⟩
  cases M with
  | noop =>
    unfold ModIdle at hidle
    rw [show LowerModV.ent .noop = NoopV.ent from rfl] at hgrab hu'
    rw [hidle] at hu'
    exact Or.inl ⟨rfl, hbits'', hgrab, hu'⟩
  | fail =>
    rcases hidle with ⟨h1, h2, hs1, hs2⟩
    rw [show LowerModV.ent .fail = FailV.ent from rfl] at hgrab hu' hoth
    rw [h1] at hu' hoth
    have hneq : ∀ u : FailV, u ≠ .ent → u ≠ .inp → μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
      fun u ha hb => hoth _ (hemb.disj_ext u).1
        (fun h => ha (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => hb (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
    exact Or.inl ⟨hbits'', hgrab, hu',
      by rw [hneq .om (by decide) (by decide)]; exact h2,
      ⟨by rw [hneq (.sink .d) (by decide) (by decide)]; exact hs1,
       by rw [hneq (.sink .b) (by decide) (by decide)]; exact hs2⟩⟩
  | port v k s =>
    rcases hidle with ⟨⟨st, hc, hph⟩, hraw⟩
    have hdisj : ∀ (u : CallV) (r : Raw4V), emb (.inl u) ≠ emb (.inr r) :=
      fun u r h => Sum.noConfusion (hemb.inj h)
    have hrc := rawCall_enter (modEmbedded_port_call hemb) (modEmbedded_port_raw hemb) hdisj
      hc hph hraw hbits (outerPortsSafe_port_to_other houter) hu hgrab hu' hoth
    rcases hrc.1 with hp1 | hd
    · exact Or.inl ⟨rfl, hp1⟩
    · exact Or.inr hd
  | choice m0 m1 =>
    rcases hidle with ⟨h1, h2, hm0, hm1⟩
    rw [show LowerModV.ent (.choice m0 m1) = .inl .ent from rfl] at hgrab hu' hoth
    rw [h1] at hu' hoth
    have hneq : ∀ u : LowerModV (.choice m0 m1), u ≠ .inl .ent → u ≠ .inl .inp →
        μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
      fun u ha hb => hoth _ (hemb.disj_ext u).1
        (fun h => ha (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => hb (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
    refine Or.inl (Or.inl ⟨rfl, hbits'', hgrab, hu',
      by rw [hneq (.inl .out) (fun h => ChoiceV.noConfusion (Sum.inl.inj h))
              (fun h => ChoiceV.noConfusion (Sum.inl.inj h))]; exact h2,
      modIdle_congr hm0 (fun x => hneq (.inr (.inl x)) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)),
      modIdle_congr hm1 (fun y => hneq (.inr (.inr y)) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h))⟩)
  | seq2 m0 m1 =>
    rcases hidle with ⟨⟨st, hc, hph⟩, hm0, hm1⟩
    rw [show LowerModV.ent (.seq2 m0 m1) = .inl (.logic .A) from rfl] at hgrab hu' hoth
    have hce := callV_enter (modEmbedded_seq2_call hemb) hc hph hu hgrab hu' hoth
    have hm0' := modIdle_congr hm0 (fun x => hce.2.2.2.2.2 _ (hemb.disj_ext (.inr (.inl x))).1
      (fun u h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
    have hm1' := modIdle_congr hm1 (fun y => hce.2.2.2.2.2 _ (hemb.disj_ext (.inr (.inr y))).1
      (fun u h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
    rcases hph with hc_cl | hc_di
    · rcases hce.2.2.2.1 hc_cl with hlive | hdead
      · exact Or.inl (Or.inl ⟨rfl, hbits'', ⟨_, .x0, hce.1, hlive, hce.2.1⟩, hm0', hm1'⟩)
      · exact Or.inr (Or.inl ⟨Or.inl hm1', Or.inl ⟨hbits'', ⟨_, .x0, hce.1, hdead, hce.2.2.1, hce.2.1⟩, hm0'⟩⟩)
    · exact Or.inr (Or.inl ⟨Or.inl hm1', Or.inl ⟨hbits'', ⟨_, .x0, hce.1, hce.2.2.2.2.1 hc_di, hce.2.2.1, hce.2.1⟩, hm0'⟩⟩)
  | forallVar v s0 s1 body =>
    rcases hidle with ⟨hde, hbe, hcalls, hraws, hbody⟩
    rcases hcalls .c1 with ⟨st1, hc1, hph1⟩
    rw [show LowerModV.ent (.forallVar v s0 s1 body) = .inr (.inl (.c1, .logic .A)) from rfl] at hgrab hu' hoth
    have hce := callV_enter (modEmbedded_forall_call hemb .c1) hc1 hph1 hu hgrab hu' hoth
    have hfr := hce.2.2.2.2.2
    have hne_c1 : ∀ u : LowerModV (.forallVar v s0 s1 body),
        (∀ c : CallV, u ≠ .inr (.inl (.c1, c))) →
        μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
      fun u hne => hfr _ (hemb.disj_ext u).1 (fun c h => hne c (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
    have hcall_other (idx : ForallCallIdx) (hne : idx ≠ .c1) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
      rcases hcalls idx with ⟨st, hc, hph⟩
      exact ⟨st, forallCallAt_congr hc
        (callTok_none_of_idle_or_ret hc.1 (by rcases hph with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        (fun c => hne_c1 _ (fun c' h => hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)), hph⟩
    have hraw_keep (ridx : ForallRawIdx) : Raw4Rest (fun r => emb (.inr (.inr (.inl (ridx, r))))) μ' :=
      raw4Rest_congr (hraws ridx) (fun r => hne_c1 _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
    have hsub' : ForallSubIdle emb caller ret μ' :=
      ⟨by rw [hne_c1 (.inl .de) (fun _ h => Sum.noConfusion h)]; exact hde,
       by rw [hne_c1 (.inl .be) (fun _ h => Sum.noConfusion h)]; exact hbe,
       hcall_other .cb (by decide), hcall_other .p0 (by decide), hcall_other .p1 (by decide),
       hraw_keep .p0, hraw_keep .p1,
       modIdle_congr hbody (fun x => hne_c1 _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))⟩
    have hc2' := hcall_other .c2 (by decide)
    have hc3' := hcall_other .c3 (by decide)
    have hc4' := hcall_other .c4 (by decide)
    have lift_opt {idx : ForallCallIdx}
        (h : ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
      rcases h with ⟨st, hc, hp⟩
      exact ⟨st, hc, by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    rcases hph1 with hcl1 | hdi1
    · rcases hce.2.2.2.1 hcl1 with hlive | hdead
      · exact Or.inl (Or.inl ⟨hc2', hc3', hc4', hraw_keep .p2, hraw_keep .p3,
          Or.inl ⟨rfl, hbits'', ⟨_, .x0, hce.1, hlive, hce.2.1⟩, hsub'⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨false, lift_opt hc3', lift_opt hc2', lift_opt hc4',
          hraw_keep .p2, hraw_keep .p3, Or.inl ⟨hbits'', ⟨_, .x0, hce.1, hdead, hce.2.2.1, hce.2.1⟩, hsub'⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨false, lift_opt hc3', lift_opt hc2', lift_opt hc4',
        hraw_keep .p2, hraw_keep .p3, Or.inl ⟨hbits'', ⟨_, .x0, hce.1, hce.2.2.2.2.1 hdi1, hce.2.2.1, hce.2.1⟩, hsub'⟩⟩))

/-- Start Phase 2 on a split module `M` when `ent M` becomes uniquely single in `μ'`
    and all other vertices inside `M` are unchanged from `μ`. -/
theorem modRun_p2_enter {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hsplit : ModSplit Φ M emb caller ret μ)
    (hbits : AllBitsRest Φ val μ')
    (houter : OuterPortsSafe Φ emb μ')
    (hu : HTUniqueAt μ' (.inr (.inl (emb (LowerModV.ent M)))))
    (hframe : ∀ u : LowerModV M, u ≠ LowerModV.ent M →
      μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u)))) :
    ModRun Φ M emb caller ret (.p2 val) μ' := by
  cases M with
  | noop =>
    exact ⟨hbits, hu, by rw [hframe NoopV.out (fun h => NoopV.noConfusion h)]; exact hsplit.2⟩
  | fail =>
    exact False.elim hsplit
  | port v k s =>
    rcases hsplit with ⟨⟨st, hc, hph⟩, hraw⟩
    have ⟨hc1, htok1, _, hph1⟩ := callAt_unwind hc hph hu
      (fun u hne => hframe (.inl u) (fun h => hne (Sum.inl.inj h)))
    have hraw' := raw4Rest_congr hraw (fun r => hframe (.inr r) (fun h => Sum.noConfusion h))
    exact ⟨outerPortsSafe_port_to_other houter, _, hc1, hph1, ⟨.A, htok1⟩, hraw', hbits⟩
  | choice m0 m1 =>
    rcases hsplit with ⟨_, hm, hbr⟩
    refine Or.inl ⟨hbits, hu, by rw [hframe (.inl .m) (fun h => ChoiceV.noConfusion (Sum.inl.inj h))]; exact hm, ?_⟩
    rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨modSplit_congr h0 (fun x => hframe (.inr (.inl x)) (fun h => Sum.noConfusion h)),
                    modIdle_congr h1 (fun y => hframe (.inr (.inr y)) (fun h => Sum.noConfusion h))⟩
    · exact Or.inr ⟨modIdle_congr h0 (fun x => hframe (.inr (.inl x)) (fun h => Sum.noConfusion h)),
                    modSplit_congr h1 (fun y => hframe (.inr (.inr y)) (fun h => Sum.noConfusion h))⟩
  | seq2 m0 m1 =>
    rcases hsplit with ⟨⟨st, hc, hph⟩, hm0, hm1⟩
    have ⟨hc1, htok1, _, hph1⟩ := callAt_unwind hc hph hu
      (fun u hne => hframe (.inl u) (fun h => hne (Sum.inl.inj h)))
    exact Or.inl ⟨hbits, ⟨_, .A, hc1, hph1, htok1⟩,
      modIdle_congr hm0 (fun x => hframe (.inr (.inl x)) (fun h => Sum.noConfusion h)),
      modSplit_congr hm1 (fun y => hframe (.inr (.inr y)) (fun h => Sum.noConfusion h))⟩
  | forallVar v s0 s1 body =>
    rcases hsplit with ⟨hde, hbe, hcalls, hraws, hbody⟩
    rcases hcalls .c1 with ⟨st1, hc1, hph1⟩
    have ⟨hc1', htok1, _, hph1'⟩ := callAt_unwind hc1 hph1 hu
      (fun u hne => hframe (.inr (.inl (.c1, u))) (fun h => hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2))
    have hcall_ret (idx : ForallCallIdx) (hne : idx ≠ .c1)
        (h : ∃ st, ForallCallAt emb caller ret idx st μ ∧ callPhase st = .liveReturned) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ callPhase st = .liveReturned := by
      rcases h with ⟨st, hc, hp⟩
      exact ⟨st, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (Or.inr (Or.inr hp)))
        (fun u => hframe (.inr (.inl (idx, u))) (fun h => hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)), hp⟩
    have hcall_idle (idx : ForallCallIdx) (hne : idx ≠ .c1)
        (h : ∃ st, ForallCallAt emb caller ret idx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
      rcases h with ⟨st, hc, hp⟩
      exact ⟨st, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        (fun u => hframe (.inr (.inl (idx, u))) (fun h => hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)), hp⟩
    have hraw_keep (ridx : ForallRawIdx) : Raw4Rest (fun r => emb (.inr (.inr (.inl (ridx, r))))) μ' :=
      raw4Rest_congr (hraws ridx) (fun r => hframe (.inr (.inr (.inl (ridx, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h)))
    have hsub : ForallSubIdle emb caller ret μ' :=
      ⟨by rw [hframe (.inl .de) (fun h => Sum.noConfusion h)]; exact hde,
       by rw [hframe (.inl .be) (fun h => Sum.noConfusion h)]; exact hbe,
       hcall_idle .cb (by decide) (hcalls .cb),
       hcall_idle .p0 (by decide) (hcalls .p0),
       hcall_idle .p1 (by decide) (hcalls .p1),
       hraw_keep .p0, hraw_keep .p1,
       modIdle_congr hbody (fun x => hframe (.inr (.inr (.inr x))) (fun h => Sum.noConfusion (Sum.inr.inj h)))⟩
    exact ⟨hsub, Or.inl ⟨hbits, ⟨_, .A, hc1', hph1', htok1⟩,
      hcall_ret .c2 (by decide) (hcalls .c2),
      hcall_ret .c3 (by decide) (hcalls .c3),
      hcall_ret .c4 (by decide) (hcalls .c4),
      hraw_keep .p2, hraw_keep .p3⟩⟩

/-- In any `ModSplit`, `ent M` is matched to `caller`. -/
theorem modSplit_ent_eq {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (h : ModSplit Φ M emb caller ret μ) :
    μ.val (.inr (.inl (emb (LowerModV.ent M)))) = caller := by
  cases M with
  | noop => exact h.1
  | fail => exact False.elim h
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, _⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    change μ.val (.inr (.inl (emb (.inl (.logic .A))))) = caller
    rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl
  | choice m0 m1 => exact h.1
  | seq2 m0 m1 =>
    rcases h with ⟨⟨st, hc, hph⟩, _, _⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    change μ.val (.inr (.inl (emb (.inl (.logic .A))))) = caller
    rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl
  | forallVar v s0 s1 body =>
    rcases h with ⟨_, _, hcalls, _, _⟩
    rcases hcalls .c1 with ⟨st, hc, hph⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    change μ.val (.inr (.inl (emb (.inr (.inl (.c1, .logic .A)))))) = caller
    rw [hc.2.1 .A, hb.2.2.2.2.1]; rfl

/-- Helper: in any `CallAt` where `callPhase st` is `idleClean ∨ idleDirty ∨ liveReturned ∨ liveWaitP1 ∨ deadWaitP1`,
    `O` is matched to `o0` and therefore wants `mOut`. -/
theorem callAt_O_wants {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hembC : CallEmbedded (lowerHT Φ) embC caller mEnt mOut ret)
    (hc : CallAt embC caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned ∨
           callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1) :
    HTMatchedWants (lowerHT Φ) (embC (.logic .O)) (μ.val (embC (.logic .O))) mOut := by
  have hb := callState_phase_basic hc.1
  have hO : μ.val (embC (.logic .O)) = embC (.logic .o0) := by
    rcases hph with h | h | h | h | h <;> rw [h] at hb
    · rw [hc.2.1 .O, hb.2.2.2.1]; rfl
    · rw [hc.2.1 .O, hb.2.2.2.1]; rfl
    · rw [hc.2.1 .O, hb.2.2.2.1]; rfl
    · rw [hc.2.1 .O, hb.2.2.2]; rfl
    · rw [hc.2.1 .O, hb.2.2.2]; rfl
  left; rw [callEmb_node hembC (.logic .O), hO]; simp [callHTNode, HTNode.outs, optToList]

/-- Every active `ModRun` state is unstable (using `hret` only in `.p1`). -/
theorem modRun_not_stable {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret)
    (h : ModRun Φ M emb caller ret mode μ)
    (hret : ∀ val0 val, mode = .p1 val0 val →
      HTMatchedWants (lowerHT Φ) ret (μ.val ret) (.inr (.inl (emb (LowerModV.out M))))) :
    ¬ HTStable (lowerHT Φ) μ := by
  induction M generalizing caller ret mode with
  | noop =>
    cases mode with
    | p1 v0 v1 =>
      exact ht_not_stable_of_matchedWants h.2.2.2 (hret v0 v1 rfl)
    | p2 v1 =>
      have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb NoopV.out)))
          (μ.val (.inr (.inl (emb NoopV.out)))) (.inr (.inl (emb NoopV.ent))) := by
        left; rw [hemb.node_eq NoopV.out, h.2.2]; simp [modHTNode, HTNode.outs, optToList]
      exact ht_not_stable_of_matchedWants h.2.1 hmw
    | dead _ => exact False.elim h
  | fail =>
    cases mode with
    | p1 v0 v1 =>
      have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (FailV.sink .d))))
          (μ.val (.inr (.inl (emb (FailV.sink .d))))) (.inr (.inl (emb FailV.inp))) := by
        left; rw [hemb.node_eq (FailV.sink .d), h.2.2.2.2.1]
        simp [modHTNode, sinkHTNode, HTNode.outs, optToList]
      exact ht_not_stable_of_matchedWants h.2.2.1 hmw
    | p2 _ => exact False.elim h
    | dead _ => exact False.elim h
  | port v k s =>
    cases mode with
    | p1 v0 v1 =>
      exact rawCallP1_not_stable (modEmbedded_port_call hemb) (modEmbedded_port_raw hemb) h.2 (hret v0 v1 rfl)
    | p2 v1 =>
      exact rawCallP2_not_stable (modEmbedded_port_call hemb) h
    | dead v1 =>
      exact rawCallDead_not_stable (modEmbedded_port_call hemb) (modEmbedded_port_raw hemb) h
  | choice m0 m1 ih0 ih1 =>
    have hemb0 := modEmbedded_choice_left hemb
    have hemb1 := modEmbedded_choice_right hemb
    cases mode with
    | p1 v0 v1 =>
      rcases h with ⟨_, _, _, hu, _, hm0, _⟩ | ⟨_, hout, hr0, _⟩ | ⟨_, hout, _, hr1⟩ | ⟨_, _, hu, _⟩
      · exact ht_not_stable_of_matchedWants hu (modIdle_ent_wants hemb0 hm0)
      · exact ih0 hemb0 hr0 (fun _ _ _ => by
          left; rw [hemb.node_eq (.inl .out), hout]; simp [modHTNode, HTNode.outs, optToList])
      · exact ih1 hemb1 hr1 (fun _ _ _ => by
          right; rw [hemb.node_eq (.inl .out), hout]; simp [modHTNode])
      · exact ht_not_stable_of_matchedWants hu (hret v0 v1 rfl)
    | p2 v1 =>
      rcases h with ⟨_, hu, _, hbr⟩ | ⟨_, _, hr0, _⟩ | ⟨_, _, _, hr1⟩ | ⟨_, _, hm, hu, _, _⟩
      · have hinp : μ.val (.inr (.inl (emb (.inl .inp)))) = .inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))) ∨
            μ.val (.inr (.inl (emb (.inl .inp)))) = .inr (.inl (emb (.inr (.inr (LowerModV.ent m1))))) := by
          rcases hbr with ⟨hs0, _⟩ | ⟨_, hs1⟩
          · left; have := modSplit_ent_eq hs0; rw [← this, μ.prop]
          · right; have := modSplit_ent_eq hs1; rw [← this, μ.prop]
        have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (.inl .inp))))
            (μ.val (.inr (.inl (emb (.inl .inp))))) (.inr (.inl (emb (.inl .ent)))) := by
          left; rw [hemb.node_eq (.inl .inp)]
          rcases hinp with h1 | h1 <;> (rw [h1]; simp [modHTNode, HTNode.outs, optToList])
        exact ht_not_stable_of_matchedWants hu hmw
      · exact ih0 hemb0 hr0 (fun _ _ h => by cases h)
      · exact ih1 hemb1 hr1 (fun _ _ h => by cases h)
      · have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (.inl .m))))
            (μ.val (.inr (.inl (emb (.inl .m))))) (.inr (.inl (emb (.inl .out)))) := by
          left; rw [hemb.node_eq (.inl .m), hm]; simp [modHTNode, HTNode.outs, optToList]
        exact ht_not_stable_of_matchedWants hu hmw
    | dead v1 =>
      rcases h with ⟨hr0, _⟩ | ⟨_, hr1⟩
      · exact ih0 hemb0 hr0 (fun _ _ h => by cases h)
      · exact ih1 hemb1 hr1 (fun _ _ h => by cases h)
  | seq2 m0 m1 ih0 ih1 =>
    have hembC := modEmbedded_seq2_call hemb
    have hemb0 := modEmbedded_seq2_left hemb
    have hemb1 := modEmbedded_seq2_right hemb
    cases mode with
    | p1 v0 v1 =>
      rcases h with ⟨_, _, ⟨st, u, hc, hph, htok⟩, hm0, _⟩ |
        ⟨⟨st, hc, hph⟩, hr0, _⟩ |
        ⟨_, _, ⟨st, u, hc, hph, htok⟩, _, _⟩ |
        ⟨_, _, hr0, _⟩ |
        ⟨_, _, ⟨st, u, hc, hph, htok⟩, _, hm1⟩ |
        ⟨_, _, val1, _, hr1⟩
      · exact callAt_not_stable_logic hembC hc htok (fun _ => modIdle_ent_wants hemb0 hm0)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · exact ih0 hemb0 hr0 (fun _ _ _ => callAt_O_wants hembC hc (Or.inr (Or.inr (Or.inr (Or.inl hph)))))
      · exact callAt_not_stable_logic hembC hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · exact ih0 hemb0 hr0 (fun _ _ h => by cases h)
      · exact callAt_not_stable_logic hembC hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun _ => modIdle_ent_wants hemb1 hm1)
      · exact ih1 hemb1 hr1 (fun _ _ _ => hret v0 v1 rfl)
    | p2 v1 =>
      rcases h with ⟨_, ⟨st, u, hc, hph, htok⟩, _, _⟩ | ⟨_, _, hr1⟩
      · exact callAt_not_stable_logic hembC hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · exact ih1 hemb1 hr1 (fun _ _ h => by cases h)
    | dead v1 =>
      rcases h with ⟨_, h0⟩ | ⟨_, _, hr1⟩
      · rcases h0 with ⟨_, ⟨st, u, hc, hph, _, htok⟩, hm0⟩ |
          ⟨⟨st, hc, hph⟩, v0', hr0⟩ |
          ⟨_, ⟨st, u, hc, hph, hcs, htok⟩, _⟩ |
          ⟨_, hr0⟩ | hr0
        · exact callAt_not_stable_logic hembC hc htok (fun _ => modIdle_ent_wants hemb0 hm0)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact ih0 hemb0 hr0 (fun _ _ _ => callAt_O_wants hembC hc (Or.inr (Or.inr (Or.inr (Or.inr hph)))))
        · exact callAt_not_stable_logic hembC hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).1; rw [hcs] at this; cases this)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact ih0 hemb0 hr0 (fun _ _ h => by cases h)
        · exact ih0 hemb0 hr0 (fun _ _ h => by cases h)
      · exact ih1 hemb1 hr1 (fun _ _ h => by cases h)
  | forallVar v s0 s1 body ih =>
    have hembB := modEmbedded_forall_body hemb
    have hc_call := fun idx => modEmbedded_forall_call hemb idx
    have hraw_all := modEmbedded_forall_raw hemb
    have hde_wants : ∀ {cIdx : ForallCallIdx}, (cIdx = .c1 ∨ cIdx = .c3) →
        ForallSubIdle emb caller ret μ →
        HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (.inl .de))))
          (μ.val (.inr (.inl (emb (.inl .de))))) (.inr (.inl (emb (.inr (.inl (cIdx, .logic .E)))))) := by
      intro cIdx hcIdx hsub
      rcases hcIdx with rfl | rfl
      · left; rw [hemb.node_eq (.inl .de), hsub.1]; simp [modHTNode, HTNode.outs, optToList]
      · right; rw [hemb.node_eq (.inl .de), hsub.1]; simp [modHTNode]
    have hsubP1_ns : ∀ (which : Bool) (v0 v1 : Fin Φ.qprefix.length → Bool),
        (∃ st, ForallCallAt emb caller ret .c1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned ∨ callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)) →
        (∃ st, ForallCallAt emb caller ret .c3 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned ∨ callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)) →
        (μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) ∧
         ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .di)))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
            ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
              (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ) ∨
          (μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
            ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
              ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
                (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ) ∨
             ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP1) ∧
              ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
                (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) (.p1 v0 v1) μ) ∨
             (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
              ModSplit Φ body (fun x => emb (.inr (.inr (.inr x))))
                (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ) ∨
             (LowerModSound body v0 v1 ∧
              (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP2) ∧
              ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
                (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) (.p2 v1) μ) ∨
             (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
              (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
              ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
                (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ))) ∨
          (LowerModSound body v0 v1 ∧
            μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
            ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
              (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ ∧
            ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .bi)))) ∧
              (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
             (RawCallP1 Φ v .r0 s0 (fun u => emb (.inr (.inl (.p0, u)))) (fun r => emb (.inr (.inr (.inl (.p0, r)))))
                (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) v1 μ ∧
              (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
             (RawCallP1 Φ v .r1 s1 (fun u => emb (.inr (.inl (.p1, u)))) (fun r => emb (.inr (.inr (.inl (.p1, r)))))
                (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) v1 μ ∧
              (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
              Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ))))) →
        ¬ HTStable (lowerHT Φ) μ := by
      intro which v0 v1 ⟨s1', hc1', hp1'⟩ ⟨s3', hc3', hp3'⟩ ⟨_, hsub⟩
      rcases hsub with ⟨_, _, hu, _, ⟨scb, hccb, hpcb⟩, _, _, _, _, _⟩ |
        ⟨hbe, _, _, _, _, hcb⟩ |
        ⟨_, _, _, _, _, hbi⟩
      · exact ht_not_stable_of_matchedWants hu (callAt_idle_ent_wants (hc_call .cb) hccb hpcb)
      · rcases hcb with ⟨_, _, ⟨st, u, hc, hph, htok⟩, hbd⟩ |
          ⟨⟨st, hc, hph⟩, hbd⟩ |
          ⟨_, _, ⟨st, u, hc, hph, htok⟩, _⟩ |
          ⟨_, _, hbd⟩ |
          ⟨_, _, ⟨st, u, hc, hph, htok⟩, _⟩
        · exact callAt_not_stable_logic (hc_call .cb) hc htok (fun _ => modIdle_ent_wants hembB hbd)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact ih hembB hbd (fun _ _ _ => callAt_O_wants (hc_call .cb) hc (Or.inr (Or.inr (Or.inr (Or.inl hph)))))
        · exact callAt_not_stable_logic (hc_call .cb) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact ih hembB hbd (fun _ _ h => by cases h)
        · exact callAt_not_stable_logic (hc_call .cb) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun _ => by left; dsimp only [forallCallPorts]; rw [hemb.node_eq (.inl .be), hbe]; simp [modHTNode, HTNode.outs, optToList])
      · rcases hbi with ⟨_, hu, ⟨sp0, hcp0, hpp0⟩, _, _, _⟩ | ⟨hr0, _, _⟩ | ⟨hr1, _, _⟩
        · exact ht_not_stable_of_matchedWants hu (callAt_idle_ent_wants (hc_call .p0) hcp0 hpp0)
        · exact rawCallP1_not_stable (hc_call .p0) hraw_all.1 hr0 (callAt_O_wants (hc_call .c1) hc1' hp1')
        · exact rawCallP1_not_stable (hc_call .p1) hraw_all.2.1 hr1 (callAt_O_wants (hc_call .c3) hc3' hp3')
    have hsubP2_ns : ∀ (which : Bool) (v1 : Fin Φ.qprefix.length → Bool),
        (ModIdle Φ body (fun x => emb (.inr (.inr (.inr x))))
          (.inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))) (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) μ ∧
         (∃ st, ForallCallAt emb caller ret (if which then .p0 else .p1) st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
         Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p0 else .p1, r))))) μ ∧
         ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .de)))) ∧
            μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
            (∃ st, ForallCallAt emb caller ret (if which then .p1 else .p0) st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (AllBitsRest Φ v1 μ ∧
            μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) ∧
            (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
            (∃ st, ForallCallAt emb caller ret (if which then .p1 else .p0) st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (AllBitsRest Φ v1 μ ∧
            μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            HTUniqueAt μ (.inr (.inl (emb (.inl .be)))) ∧
            μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            (∃ st, ForallCallAt emb caller ret (if which then .p1 else .p0) st μ ∧ callPhase st = .liveReturned) ∧
            Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
          (μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
            μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
            (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
            RawCallP2 Φ v (if which then .r1 else .r0) (if which then s1 else s0)
              (fun u => emb (.inr (.inl (if which then .p1 else .p0, u))))
              (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r)))))
              (.inr (.inl (emb (.inl .bi))))
              (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O)))))) v1 μ))) →
        ¬ HTStable (lowerHT Φ) μ := by
      intro which v1 ⟨_, _, _, hsub⟩
      rcases hsub with ⟨_, hu, hdi, _, _, _, _, _⟩ |
        ⟨_, _, _, _, ⟨st, u, hc, hph, htok⟩, _, _⟩ |
        ⟨_, _, hu, hbi, _, _, _⟩ |
        ⟨_, _, _, hp2⟩
      · have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (.inl .di))))
            (μ.val (.inr (.inl (emb (.inl .di))))) (.inr (.inl (emb (.inl .de)))) := by
          left; rw [hemb.node_eq (.inl .di), hdi]; simp [modHTNode, HTNode.outs, optToList]
        exact ht_not_stable_of_matchedWants hu hmw
      · exact callAt_not_stable_logic (hc_call .cb) hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · have hmw : HTMatchedWants (lowerHT Φ) (.inr (.inl (emb (.inl .bi))))
            (μ.val (.inr (.inl (emb (.inl .bi))))) (.inr (.inl (emb (.inl .be)))) := by
          left; rw [hemb.node_eq (.inl .bi), hbi]
          cases which <;> simp [modHTNode, HTNode.outs, optToList]
        exact ht_not_stable_of_matchedWants hu hmw
      · cases which
        · exact rawCallP2_not_stable (hc_call .p0) hp2
        · exact rawCallP2_not_stable (hc_call .p1) hp2
    cases mode with
    | p1 v0 v1 =>
      rcases h with ⟨hc2, hc3, _, _, _, hst1⟩ |
        ⟨_, _, _, hc3, _, _, _, hr2⟩ |
        ⟨a1, _, _, hc1, _, _, _, _, hst3⟩ |
        ⟨a1, _, _, _, _, _, _, _, _, _, hr4⟩
      · rcases hst1 with ⟨_, _, ⟨st, u, hc, hph, htok⟩, hsub⟩ |
          ⟨⟨st, hc, hph⟩, hsp1⟩ |
          ⟨_, _, _, ⟨st, u, hc, hph, htok⟩, _⟩ |
          ⟨_, _, _, hsp2⟩ |
          ⟨_, _, _, ⟨st, u, hc, hph, htok⟩, _⟩
        · exact callAt_not_stable_logic (hc_call .c1) hc htok
            (fun _ => hde_wants (Or.inl rfl) hsub)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · rcases hc3 with ⟨s3, h3, hp3⟩
          exact hsubP1_ns false v0 v1
            ⟨st, hc, Or.inr (Or.inr (Or.inr (Or.inl hph)))⟩
            ⟨s3, h3, by rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩ hsp1
        · exact callAt_not_stable_logic (hc_call .c1) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact hsubP2_ns false v1 hsp2
        · rcases hc2 with ⟨s2, h2, hp2⟩
          exact callAt_not_stable_logic (hc_call .c1) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun _ => callAt_idle_ent_wants (hc_call .c2) h2 hp2)
      · rcases hc3 with ⟨s3, h3, hp3⟩
        exact rawCallP1_not_stable (hc_call .c2) hraw_all.2.2.1 hr2 (callAt_idle_ent_wants (hc_call .c3) h3 hp3)
      · rcases hst3 with ⟨_, _, ⟨st, u, hc, hph, htok⟩, hsub⟩ |
          ⟨⟨st, hc, hph⟩, hsp1⟩ |
          ⟨_, _, _, ⟨st, u, hc, hph, htok⟩, _⟩ |
          ⟨_, _, _, hsp2⟩ |
          ⟨_, _, _, ⟨st, u, hc, hph, htok⟩, _⟩
        · exact callAt_not_stable_logic (hc_call .c3) hc htok
            (fun _ => hde_wants (Or.inr rfl) hsub)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · rcases hc1 with ⟨s1', h1', hp1'⟩
          exact hsubP1_ns true (Function.update a1 v true) v1
            ⟨s1', h1', Or.inr (Or.inr (Or.inl hp1'))⟩
            ⟨st, hc, Or.inr (Or.inr (Or.inr (Or.inl hph)))⟩ hsp1
        · exact callAt_not_stable_logic (hc_call .c3) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact hsubP2_ns true v1 hsp2
        · rcases ‹∃ st, ForallCallAt emb caller ret .c4 st μ ∧ _› with ⟨s4, h4, hp4⟩
          exact callAt_not_stable_logic (hc_call .c3) hc htok
            (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
            (fun _ => callAt_idle_ent_wants (hc_call .c4) h4 hp4)
      · exact rawCallP1_not_stable (hc_call .c4) hraw_all.2.2.2 hr4 (hret v0 v1 rfl)
    | p2 v1 =>
      rcases h.2 with ⟨_, ⟨st, u, hc, hph, htok⟩, _, _, _, _, _⟩ |
        ⟨_, _, _, _, hr2⟩ |
        ⟨_, _, _, ⟨st, u, hc, hph, htok⟩, _, _, _⟩ |
        ⟨_, _, _, _, hr4⟩
      · exact callAt_not_stable_logic (hc_call .c1) hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · exact rawCallP2_not_stable (hc_call .c2) hr2
      · exact callAt_not_stable_logic (hc_call .c3) hc htok
          (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).2; rw [hph] at this; rcases this with h1 | h1 <;> cases h1)
          (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
      · exact rawCallP2_not_stable (hc_call .c4) hr4
    | dead v1 =>
      rcases h with ⟨_, _, _, _, _, hr2⟩ | ⟨_, _, _, _, _, hr4⟩ | ⟨which, ho, _, _, _, _, hd⟩
      · exact rawCallDead_not_stable (hc_call .c2) hraw_all.2.2.1 hr2
      · exact rawCallDead_not_stable (hc_call .c4) hraw_all.2.2.2 hr4
      · rcases hd with ⟨_, ⟨st, u, hc, hph, _, htok⟩, hsub⟩ |
          ⟨⟨st, hc, hph⟩, v0', hsp1⟩ |
          ⟨_, ⟨st, u, hc, hph, hcs, htok⟩, _⟩ |
          ⟨_, hsp2⟩ |
          ⟨_, _, _, _, hcb⟩ |
          ⟨_, _, hp01⟩
        · cases which
          · exact callAt_not_stable_logic (hc_call .c1) hc htok
              (fun _ => hde_wants (Or.inl rfl) hsub)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
          · exact callAt_not_stable_logic (hc_call .c3) hc htok
              (fun _ => hde_wants (Or.inr rfl) hsub)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · rcases ho with ⟨so, hco, hpo⟩
          cases which
          · exact hsubP1_ns false v0' v1
              ⟨st, hc, Or.inr (Or.inr (Or.inr (Or.inr hph)))⟩
              ⟨so, hco, by rcases hpo with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))⟩ hsp1
          · exact hsubP1_ns true v0' v1
              ⟨so, hco, by rcases hpo with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))⟩
              ⟨st, hc, Or.inr (Or.inr (Or.inr (Or.inr hph)))⟩ hsp1
        · cases which
          · exact callAt_not_stable_logic (hc_call .c1) hc htok
              (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).1; rw [hcs] at this; cases this)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
          · exact callAt_not_stable_logic (hc_call .c3) hc htok
              (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).1; rw [hcs] at this; cases this)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
        · exact hsubP2_ns which v1 hsp2
        · rcases hcb with ⟨_, ⟨st, u, hc, hph, _, htok⟩, hbd⟩ |
            ⟨⟨st, hc, hph⟩, v0', hbd⟩ |
            ⟨_, ⟨st, u, hc, hph, hcs, htok⟩, _⟩ |
            ⟨_, hbd⟩ | hbd
          · exact callAt_not_stable_logic (hc_call .cb) hc htok (fun _ => modIdle_ent_wants hembB hbd)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
          · exact ih hembB hbd (fun _ _ _ => callAt_O_wants (hc_call .cb) hc (Or.inr (Or.inr (Or.inr (Or.inr hph)))))
          · exact callAt_not_stable_logic (hc_call .cb) hc htok
              (fun hE => by subst hE; have := (callTok_phase_of_E hc.1 htok).1; rw [hcs] at this; cases this)
              (fun hB => by subst hB; have := (callTok_phase_of_B hc.1 htok).2; rw [hph] at this; cases this)
          · exact ih hembB hbd (fun _ _ h => by cases h)
          · exact ih hembB hbd (fun _ _ h => by cases h)
        · rcases hp01 with ⟨_, _, hr0⟩ | ⟨_, _, hr1⟩
          · exact rawCallDead_not_stable (hc_call .p0) hraw_all.1 hr0
          · exact rawCallDead_not_stable (hc_call .p1) hraw_all.2.1 hr1

/-- Outcome of one `HTStep` from an active `ModRun` state. -/
def ModStepResult (Φ : QBF) (M : Prog Φ.qprefix.length)
    (emb : LowerModV M → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ)
    (mode : ModMode Φ.qprefix.length) (μ μ' : Matching (LowerCoreV Φ)) : Prop :=
  BitDead Φ μ' ∨
  -- Stays active inside M (same mode-kind or enters .dead), with frame outside emb ∪ bits
  ((∃ mode',
      (match mode, mode' with
       | .p1 v0 _, .p1 v0' _ => v0' = v0
       | .p1 _ _, .dead _ => True
       | .p2 v, .p2 v' => v' = v
       | .p2 _, .dead _ => True
       | .dead _, .dead _ => True
       | _, _ => False) ∧
      ModRun Φ M emb caller ret mode' μ') ∧
    (∀ x, (∀ u : LowerModV M, x ≠ .inr (.inl (emb u))) →
      (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x)) ∨
  -- Exits P1 by grabbing `ret`
  (∃ val0 val val1, mode = .p1 val0 val ∧
    LowerModSound M val0 val1 ∧
    ModSplit Φ M emb caller ret μ' ∧
    AllBitsRest Φ val1 μ' ∧
    HTUniqueAt μ' (μ.val ret) ∧
    μ'.val ret = .inr (.inl (emb (LowerModV.out M))) ∧
    HTMatchedWants (lowerHT Φ) ret (μ.val ret) (.inr (.inl (emb (LowerModV.out M)))) ∧
    (∀ x, x ≠ .inr (.inl (emb (LowerModV.out M))) → x ≠ ret → x ≠ μ.val ret → μ'.val x = μ.val x) ∧
    HTUniqueAt μ (.inr (.inl (emb (LowerModV.out M))))) ∨
  -- Exits P2 by making `ret` uniquely single
  (∃ val, mode = .p2 val ∧
    ModIdle Φ M emb caller ret μ' ∧
    AllBitsRest Φ val μ' ∧
    HTUniqueAt μ' ret ∧
    (∀ x, x ≠ ret → (∀ u : LowerModV M, x ≠ .inr (.inl (emb u))) → μ'.val x = μ.val x))

theorem portSpec_to_lowerModSound {n : ℕ} {v : Fin n} {k : PortKind} {s : ℕ}
    {val0 : Fin n → Bool} (h : PortSpec k (val0 v) (portOutVal k)) :
    LowerModSound (.port v k s) val0 (Function.update val0 v (portOutVal k)) := by
  cases k with
  | r0 =>
    simp only [PortSpec, portOutVal] at h ⊢
    exact ⟨h.1, by funext w; by_cases hw : w = v <;> simp [Function.update, hw, h.1]⟩
  | r1 =>
    simp only [PortSpec, portOutVal] at h ⊢
    exact ⟨h.1, by funext w; by_cases hw : w = v <;> simp [Function.update, hw, h.1]⟩
  | f01 =>
    simp only [LowerModSound, portOutVal]
  | f10 =>
    simp only [PortSpec, portOutVal] at h ⊢
    exact ⟨h.1, rfl⟩

/-- Helper: in any `AllBitsRest Φ val μ`, no bit vertex equals a uniquely-single vertex. -/
theorem bit_ne_of_unique {Φ : QBF} {val : Fin Φ.qprefix.length → Bool} {u : LowerCoreV Φ}
    {μ : Matching (LowerCoreV Φ)} (hbits : AllBitsRest Φ val μ) (hu : HTUniqueAt μ u)
    (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)) :
    (.inr (.inr ⟨v, b⟩) : LowerCoreV Φ) ≠ u := by
  intro heq
  have hself : μ.val (.inr (.inr ⟨v, b⟩)) = .inr (.inr ⟨v, b⟩) := by rw [heq]; exact (hu _).mpr rfl
  rw [hbits v b] at hself
  have hbp := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hself))
  have hbp' : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) (val v) b = b := eq_of_heq hbp.2
  have hL := lowerBitLen_ge_six Φ v
  cases b with
  | l0 => cases hval : val v <;> simp [bitPartner, hval] at hbp'
  | l1 => cases hval : val v <;> simp [bitPartner, hval] at hbp'
  | sl1 s => cases s <;> simp [bitPartner, sinkPartner] at hbp'
  | ring i =>
    have hi : i.val < lowerBitLen Φ v := i.isLt
    cases hval : val v <;> simp only [bitPartner, bitRingPartner, hval, Bool.false_eq_true, ↓reduceIte] at hbp' <;>
      split_ifs at hbp' <;>
      first
      | exact BitV.noConfusion hbp'
      | (have h1 := congrArg Fin.val (BitV.ring.inj hbp'); simp only at h1; omega)

/-- Helper: `ModRun` step for `.noop`. -/
theorem modRun_step_noop {Φ : QBF}
    {emb : LowerModV (.noop : Prog Φ.qprefix.length) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ .noop emb caller ret)
    (hret_ne_bit : ∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)), ret ≠ .inr (.inr ⟨v, b⟩))
    (h : ModRun Φ .noop emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ .noop emb caller ret mode μ μ' := by
  cases mode with
  | p1 v0 v1 =>
    rcases h with ⟨rfl, hbits, hent, hu⟩
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq NoopV.out] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    rw [hw_out] at hmw hu' hws hoth
    have hret_ne_ent : ret ≠ .inr (.inl (emb NoopV.ent)) := (hemb.disj_ext NoopV.ent).2.symm
    have hret_mate_ne_ent : μ.val ret ≠ .inr (.inl (emb NoopV.ent)) := by
      intro hEq
      have h1 : μ.val (.inr (.inl (emb NoopV.ent))) = ret := by rw [← hEq, μ.prop]
      exact hemb.caller_ne_ret (hent.symm.trans h1)
    have hent' : μ'.val (.inr (.inl (emb NoopV.ent))) = caller := by
      rw [hoth _ (fun h => NoopV.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        hret_ne_ent.symm hret_mate_ne_ent.symm]; exact hent
    have hbits' : AllBitsRest Φ v1 μ' :=
      allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (hret_ne_bit v b).symm (fun heq => by
          have h1 : μ.val (.inr (.inr ⟨v, b⟩)) = ret := by rw [heq, μ.prop]
          rw [hbits v b] at h1; exact hret_ne_bit v _ h1.symm))
    exact Or.inr (Or.inr (Or.inl ⟨v1, v1, v1, rfl, rfl, ⟨hent', by rw [← hws, μ'.prop]⟩,
      hbits', hu', hws, hmw, hoth, hu⟩))
  | p2 v1 =>
    rcases h with ⟨hbits, hu, hout⟩
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq NoopV.ent] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    rw [hout] at hu' hoth
    have hbits' : AllBitsRest Φ v1 μ' :=
      allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (fun h => Sum.noConfusion (Sum.inr.inj h)) (hret_ne_bit v b).symm)
    exact Or.inr (Or.inr (Or.inr ⟨v1, rfl, by show μ'.val (.inr (.inl (emb NoopV.ent))) = .inr (.inl (emb NoopV.out)); rw [← hws, μ'.prop], hbits', hu',
      fun x hxr hxm => hoth x (hxm NoopV.ent) (hxm NoopV.out) hxr⟩))
  | dead _ => exact False.elim h

/-- Helper: `ModRun` step for `.fail`. -/
theorem modRun_step_fail {Φ : QBF}
    {emb : LowerModV (.fail : Prog Φ.qprefix.length) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ .fail emb caller ret)
    (h : ModRun Φ .fail emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ .fail emb caller ret mode μ μ' := by
  cases mode with
  | p1 _ _ =>
    rcases h with ⟨_, _, hu, _, hsink⟩
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq FailV.inp] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    have hsd : μ.val (.inr (.inl (emb (FailV.sink .d)))) = .inr (.inl (emb (FailV.sink .a))) := hsink.1
    rw [hsd] at hu' hoth
    have hse : SinkEmbedded (lowerHT Φ) (fun s => .inr (.inl (emb (FailV.sink s))))
        (.inr (.inl (emb FailV.inp))) :=
      ⟨fun _ _ h => FailV.sink.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
       fun s => by rw [hemb.node_eq (FailV.sink s)]; rfl⟩
    have hst : SinkTrapped (fun s => .inr (.inl (emb (FailV.sink s)))) (.inr (.inl (emb FailV.inp))) μ' :=
      ⟨hws, Or.inl ⟨hu', by
        rw [hoth _ (fun h => FailV.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => SinkV.noConfusion (FailV.sink.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => SinkV.noConfusion (FailV.sink.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]
        exact hsink.2⟩⟩
    exact Or.inl (Or.inl (Or.inl ⟨_, _, hse, hst⟩))
  | p2 _ => exact False.elim h
  | dead _ => exact False.elim h

/-- Helper: `ModRun` step for `.port v k s`. -/
theorem modRun_step_port {Φ : QBF} {v : Fin Φ.qprefix.length} {k : PortKind} {s : ℕ}
    {emb : LowerModV (.port v k s) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.port v k s) emb caller ret)
    (hret_ne_bit : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')), ret ≠ .inr (.inr ⟨v', b⟩))
    (h : ModRun Φ (.port v k s) emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.port v k s) emb caller ret mode μ μ' := by
  have hembC := modEmbedded_port_call hemb
  have hembR := modEmbedded_port_raw hemb
  have hdisj : ∀ (u : CallV) (r : Raw4V), emb (.inl u) ≠ emb (.inr r) :=
    fun u r heq => Sum.noConfusion (hemb.inj heq)
  have hret_ne_R : ∀ r : Raw4V, ret ≠ .inr (.inl (emb (.inr r))) :=
    fun r heq => (hemb.disj_ext (.inr r)).2 heq.symm
  cases mode with
  | p1 v0 v1 =>
    rcases h with ⟨rfl, hp1⟩
    rcases rawCallP1_step hembC hembR hdisj hret_ne_R hret_ne_bit hp1 hstep with
      hdead | ⟨hp1', hfr⟩ | ⟨v', hd', hfr⟩ | ⟨hspec, hc', hraw', hbits', hu', hgrab, hmw, hoth, huB⟩
    · exact Or.inl hdead
    · exact Or.inr (Or.inl ⟨⟨.p1 v1 v1, rfl, ⟨rfl, hp1'⟩⟩,
        fun x hx hb => hfr x (fun u => hx (.inl u)) (fun r => hx (.inr r)) (hb v)⟩)
    · exact Or.inr (Or.inl ⟨⟨.dead v', trivial, hd'⟩,
        fun x hx hb => hfr x (fun u => hx (.inl u)) (fun r => hx (.inr r)) (hb v)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v1, v1, Function.update v1 v (portOutVal k), rfl,
        portSpec_to_lowerModSound hspec, ⟨hc', hraw'⟩, hbits', hu', hgrab, hmw, hoth, huB⟩))
  | p2 v1 =>
    rcases rawCallP2_step hembC hdisj h hstep with
      hdead | ⟨hp2', hfr⟩ | ⟨hd', hfr⟩ | ⟨hc', hu', hraw', hbits', hfr⟩
    · exact Or.inl hdead
    · exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, hp2'⟩,
        fun x hx _ => hfr x (fun u => hx (.inl u))⟩)
    · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, hd'⟩,
        fun x hx _ => hfr x (fun u => hx (.inl u))⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨v1, rfl, ⟨hc', hraw'⟩, hbits', hu',
        fun x hxr hx => hfr x hxr (fun u => hx (.inl u))⟩))
  | dead v1 =>
    rcases rawCallDead_step hembC hembR hdisj h hstep with
      hdead | ⟨v', hd', hfr⟩
    · exact Or.inl hdead
    · exact Or.inr (Or.inl ⟨⟨.dead v', trivial, hd'⟩,
        fun x hx hb => hfr x (fun u => hx (.inl u)) (fun r => hx (.inr r)) (hb v)⟩)

/-- In any `ModSplit`, `out M` is matched to `ret`. -/
theorem modSplit_out_eq {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (h : ModSplit Φ M emb caller ret μ) :
    μ.val (.inr (.inl (emb (LowerModV.out M)))) = ret := by
  induction M generalizing caller ret with
  | noop => exact h.2
  | fail => exact False.elim h
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, _⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    change μ.val (.inr (.inl (emb (.inl (.logic .B))))) = ret
    rw [hc.2.1 .B, hb.2.2.2.2.2.1]; rfl
  | choice m0 m1 _ _ => exact h.2.1
  | seq2 m0 m1 _ ih1 => exact ih1 h.2.2
  | forallVar v s0 s1 body _ =>
    rcases h with ⟨_, _, hcalls, _, _⟩
    rcases hcalls .c4 with ⟨st, hc, hph⟩
    have hb := callState_phase_basic hc.1; rw [hph] at hb
    change μ.val (.inr (.inl (emb (.inr (.inl (.c4, .logic .B)))))) = ret
    rw [hc.2.1 .B, hb.2.2.2.2.2.1]; rfl

/-- In any `CallAt` with `.liveReturned`, every vertex in `CallV` is matched inside `embC ∪ {caller, ret}`. -/
theorem callAt_ret_closed {Φ : QBF} {embC : CallV → LowerCoreV Φ} {caller mEnt mOut ret : LowerCoreV Φ}
    {st : ℕ} {μ : Matching (LowerCoreV Φ)}
    (hc : CallAt embC caller mEnt mOut ret st μ) (hph : callPhase st = .liveReturned) :
    ∀ u : CallV, (∃ u' : CallV, μ.val (embC u) = embC u') ∨ μ.val (embC u) = caller ∨ μ.val (embC u) = ret := by
  have hchk : ∀ s < 162, callPhase s = .liveReturned →
      ∀ x : CallLogicV, callMate s x ≠ .port .mEnt ∧ callMate s x ≠ .port .mOut := by
    have hall : (List.range 162).all (fun s =>
      if callPhase s == .liveReturned then
        allCallLogic.all (fun x => match callMate s x with
          | .port .mEnt | .port .mOut => false | _ => true)
      else true) = true := by decide
    intro s hs hp x
    have h1 := (List.all_eq_true.mp hall) s (List.mem_range.mpr hs)
    simp only [hp, beq_self_eq_true, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 x (mem_allCallLogic x)
    cases hm : callMate s x with
    | logic _ => exact ⟨by simp, by simp⟩
    | port p =>
      cases p with
      | caller => exact ⟨by simp, by simp⟩
      | ret => exact ⟨by simp, by simp⟩
      | mEnt => rw [hm] at h2; cases h2
      | mOut => rw [hm] at h2; cases h2
  have hso1 : μ.val (embC (.so .d)) = embC (.so .a) := hc.2.2.1.1
  have hso2 : μ.val (embC (.so .b)) = embC (.so .c) := hc.2.2.1.2
  have hsg1 : μ.val (embC (.sg .d)) = embC (.sg .a) := hc.2.2.2.1.1
  have hsg2 : μ.val (embC (.sg .b)) = embC (.sg .c) := hc.2.2.2.1.2
  have hsr1 : μ.val (embC (.sr .d)) = embC (.sr .a) := hc.2.2.2.2.1.1
  have hsr2 : μ.val (embC (.sr .b)) = embC (.sr .c) := hc.2.2.2.2.1.2
  intro u
  cases u with
  | logic x =>
    rw [hc.2.1 x]
    rcases hchk st hc.1 hph x with ⟨hneE, hneO⟩
    cases hm : callMate st x with
    | logic y => exact Or.inl ⟨.logic y, rfl⟩
    | port p =>
      cases p with
      | caller => exact Or.inr (Or.inl rfl)
      | ret => exact Or.inr (Or.inr rfl)
      | mEnt => exact absurd hm hneE
      | mOut => exact absurd hm hneO
  | so s =>
    cases s with
    | d => exact Or.inl ⟨.so .a, hso1⟩
    | a => exact Or.inl ⟨.so .d, by rw [← hso1, μ.prop]⟩
    | b => exact Or.inl ⟨.so .c, hso2⟩
    | c => exact Or.inl ⟨.so .b, by rw [← hso2, μ.prop]⟩
  | sg s =>
    cases s with
    | d => exact Or.inl ⟨.sg .a, hsg1⟩
    | a => exact Or.inl ⟨.sg .d, by rw [← hsg1, μ.prop]⟩
    | b => exact Or.inl ⟨.sg .c, hsg2⟩
    | c => exact Or.inl ⟨.sg .b, by rw [← hsg2, μ.prop]⟩
  | sr s =>
    cases s with
    | d => exact Or.inl ⟨.sr .a, hsr1⟩
    | a => exact Or.inl ⟨.sr .d, by rw [← hsr1, μ.prop]⟩
    | b => exact Or.inl ⟨.sr .c, hsr2⟩
    | c => exact Or.inl ⟨.sr .b, by rw [← hsr2, μ.prop]⟩

/-- In any `ModSplit`, every vertex inside `M` is matched inside `emb ∪ {caller, ret}`. -/
theorem modSplit_closed {Φ : QBF} {M : Prog Φ.qprefix.length}
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ M emb caller ret) (h : ModSplit Φ M emb caller ret μ) :
    ∀ u : LowerModV M,
      (∃ u' : LowerModV M, μ.val (.inr (.inl (emb u))) = .inr (.inl (emb u'))) ∨
      μ.val (.inr (.inl (emb u))) = caller ∨ μ.val (.inr (.inl (emb u))) = ret := by
  induction M generalizing caller ret with
  | noop =>
    intro u; cases u with
    | ent => exact Or.inr (Or.inl h.1)
    | out => exact Or.inr (Or.inr h.2)
  | fail => exact False.elim h
  | port v k s =>
    rcases h with ⟨⟨st, hc, hph⟩, hr⟩
    intro u; rcases u with c | r
    · rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
      · exact Or.inl ⟨.inl c', hc'⟩
      · exact Or.inr (Or.inl hc')
      · exact Or.inr (Or.inr hc')
    · cases r with
      | ent => exact Or.inl ⟨.inr .a, hr.1⟩
      | a => exact Or.inl ⟨.inr .ent, by rw [← hr.1, μ.prop]⟩
      | c => exact Or.inl ⟨.inr .out, hr.2.1⟩
      | out => exact Or.inl ⟨.inr .c, by rw [← hr.2.1, μ.prop]⟩
      | sr t =>
        have hsd : μ.val (.inr (.inl (emb (.inr (.sr .d))))) = .inr (.inl (emb (.inr (.sr .a)))) := hr.2.2.1
        have hsb : μ.val (.inr (.inl (emb (.inr (.sr .b))))) = .inr (.inl (emb (.inr (.sr .c)))) := hr.2.2.2
        cases t with
        | d => exact Or.inl ⟨.inr (.sr .a), hsd⟩
        | a => exact Or.inl ⟨.inr (.sr .d), by rw [← hsd, μ.prop]⟩
        | b => exact Or.inl ⟨.inr (.sr .c), hsb⟩
        | c => exact Or.inl ⟨.inr (.sr .b), by rw [← hsb, μ.prop]⟩
  | choice m0 m1 ih0 ih1 =>
    rcases h with ⟨h1, h2, hbr⟩
    have hemb0 := modEmbedded_choice_left hemb
    have hemb1 := modEmbedded_choice_right hemb
    intro u; rcases u with ch | x | y
    · cases ch with
      | ent => exact Or.inr (Or.inl h1)
      | m => exact Or.inr (Or.inr h2)
      | inp =>
        rcases hbr with ⟨hs0, _⟩ | ⟨_, hs1⟩
        · exact Or.inl ⟨.inr (.inl (LowerModV.ent m0)), by have := modSplit_ent_eq hs0; rw [← this, μ.prop]⟩
        · exact Or.inl ⟨.inr (.inr (LowerModV.ent m1)), by have := modSplit_ent_eq hs1; rw [← this, μ.prop]⟩
      | out =>
        -- In ModSplit (.choice m0 m1), out is matched to m0.out or m1.out by modSplit_out_eq.
        rcases hbr with ⟨hs0, _⟩ | ⟨_, hs1⟩
        · exact Or.inl ⟨.inr (.inl (LowerModV.out m0)), by have := modSplit_out_eq hs0; rw [← this, μ.prop]⟩
        · exact Or.inl ⟨.inr (.inr (LowerModV.out m1)), by have := modSplit_out_eq hs1; rw [← this, μ.prop]⟩
    · rcases hbr with ⟨hs0, _⟩ | ⟨hi0, _⟩
      · rcases ih0 hemb0 hs0 x with ⟨x', hx'⟩ | hx' | hx'
        · exact Or.inl ⟨.inr (.inl x'), hx'⟩
        · exact Or.inl ⟨.inl .inp, hx'⟩
        · exact Or.inl ⟨.inl .out, hx'⟩
      · rcases modIdle_closed hemb0 hi0 x with ⟨x', _, hx'⟩
        exact Or.inl ⟨.inr (.inl x'), hx'⟩
    · rcases hbr with ⟨_, hi1⟩ | ⟨_, hs1⟩
      · rcases modIdle_closed hemb1 hi1 y with ⟨y', _, hy'⟩
        exact Or.inl ⟨.inr (.inr y'), hy'⟩
      · rcases ih1 hemb1 hs1 y with ⟨y', hy'⟩ | hy' | hy'
        · exact Or.inl ⟨.inr (.inr y'), hy'⟩
        · exact Or.inl ⟨.inl .inp, hy'⟩
        · exact Or.inl ⟨.inl .out, hy'⟩
  | seq2 m0 m1 ih0 ih1 =>
    rcases h with ⟨⟨st, hc, hph⟩, hm0, hm1⟩
    intro u; rcases u with c | x | y
    · rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
      · exact Or.inl ⟨.inl c', hc'⟩
      · exact Or.inr (Or.inl hc')
      · exact Or.inl ⟨.inr (.inr (LowerModV.ent m1)), hc'⟩
    · rcases modIdle_closed (modEmbedded_seq2_left hemb) hm0 x with ⟨x', _, hx'⟩
      exact Or.inl ⟨.inr (.inl x'), hx'⟩
    · rcases ih1 (modEmbedded_seq2_right hemb) hm1 y with ⟨y', hy'⟩ | hy' | hy'
      · exact Or.inl ⟨.inr (.inr y'), hy'⟩
      · exact Or.inl ⟨.inl (.logic .B), hy'⟩
      · exact Or.inr (Or.inr hy')
  | forallVar v s0 s1 body ih =>
    rcases h with ⟨hde, hbe, hcalls, hraws, hbody⟩
    intro u; rcases u with ctrl | ⟨idx, c⟩ | ⟨idx, r⟩ | x
    · cases ctrl with
      | de => exact Or.inl ⟨.inl .di, hde⟩
      | di => exact Or.inl ⟨.inl .de, by rw [← hde, μ.prop]⟩
      | be => exact Or.inl ⟨.inl .bi, hbe⟩
      | bi => exact Or.inl ⟨.inl .be, by rw [← hbe, μ.prop]⟩
    · rcases hcalls idx with ⟨st, hc, hph⟩
      cases idx with
      | c1 =>
        rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
        · exact Or.inl ⟨.inr (.inl (.c1, c')), hc'⟩
        · exact Or.inr (Or.inl hc')
        · exact Or.inl ⟨.inr (.inl (.c2, .logic .A)), hc'⟩
      | c2 =>
        rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
        · exact Or.inl ⟨.inr (.inl (.c2, c')), hc'⟩
        · exact Or.inl ⟨.inr (.inl (.c1, .logic .B)), hc'⟩
        · exact Or.inl ⟨.inr (.inl (.c3, .logic .A)), hc'⟩
      | c3 =>
        rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
        · exact Or.inl ⟨.inr (.inl (.c3, c')), hc'⟩
        · exact Or.inl ⟨.inr (.inl (.c2, .logic .B)), hc'⟩
        · exact Or.inl ⟨.inr (.inl (.c4, .logic .A)), hc'⟩
      | c4 =>
        rcases callAt_ret_closed hc hph c with ⟨c', hc'⟩ | hc' | hc'
        · exact Or.inl ⟨.inr (.inl (.c4, c')), hc'⟩
        · exact Or.inl ⟨.inr (.inl (.c3, .logic .B)), hc'⟩
        · exact Or.inr (Or.inr hc')
      | cb =>
        rcases callAt_idle_closed hc hph c with ⟨c', _, hc'⟩
        exact Or.inl ⟨.inr (.inl (.cb, c')), hc'⟩
      | p0 =>
        rcases callAt_idle_closed hc hph c with ⟨c', _, hc'⟩
        exact Or.inl ⟨.inr (.inl (.p0, c')), hc'⟩
      | p1 =>
        rcases callAt_idle_closed hc hph c with ⟨c', _, hc'⟩
        exact Or.inl ⟨.inr (.inl (.p1, c')), hc'⟩
    · have hr := hraws idx
      cases r with
      | ent => exact Or.inl ⟨.inr (.inr (.inl (idx, .a))), hr.1⟩
      | a => exact Or.inl ⟨.inr (.inr (.inl (idx, .ent))), by rw [← hr.1, μ.prop]⟩
      | c => exact Or.inl ⟨.inr (.inr (.inl (idx, .out))), hr.2.1⟩
      | out => exact Or.inl ⟨.inr (.inr (.inl (idx, .c))), by rw [← hr.2.1, μ.prop]⟩
      | sr t =>
        have hsd : μ.val (.inr (.inl (emb (.inr (.inr (.inl (idx, .sr .d))))))) = .inr (.inl (emb (.inr (.inr (.inl (idx, .sr .a)))))) := hr.2.2.1
        have hsb : μ.val (.inr (.inl (emb (.inr (.inr (.inl (idx, .sr .b))))))) = .inr (.inl (emb (.inr (.inr (.inl (idx, .sr .c)))))) := hr.2.2.2
        cases t with
        | d => exact Or.inl ⟨.inr (.inr (.inl (idx, .sr .a))), hsd⟩
        | a => exact Or.inl ⟨.inr (.inr (.inl (idx, .sr .d))), by rw [← hsd, μ.prop]⟩
        | b => exact Or.inl ⟨.inr (.inr (.inl (idx, .sr .c))), hsb⟩
        | c => exact Or.inl ⟨.inr (.inr (.inl (idx, .sr .b))), by rw [← hsb, μ.prop]⟩
    · rcases modIdle_closed (modEmbedded_forall_body hemb) hbody x with ⟨x', _, hx'⟩
      exact Or.inl ⟨.inr (.inr (.inr x')), hx'⟩

/-- Helper: `ModRun` step for `.choice m0 m1`. -/
theorem modRun_step_choice {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.choice m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.choice m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hret_ne_bit : ∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)), ret ≠ .inr (.inr ⟨v, b⟩))
    (ih0 : ∀ {mode0 : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inl x))) μ →
      ModRun Φ m0 (fun x => emb (.inr (.inl x)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) mode0 μ →
      ModStepResult Φ m0 (fun x => emb (.inr (.inl x)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) mode0 μ μ')
    (ih1 : ∀ {mode1 : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun y => emb (.inr (.inr y))) μ →
      ModRun Φ m1 (fun y => emb (.inr (.inr y)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) mode1 μ →
      ModStepResult Φ m1 (fun y => emb (.inr (.inr y)))
        (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) mode1 μ μ')
    (h : ModRun Φ (.choice m0 m1) emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.choice m0 m1) emb caller ret mode μ μ' := by
  have hemb0 := modEmbedded_choice_left hemb
  have hemb1 := modEmbedded_choice_right hemb
  cases mode with
  | p1 v0 v1 =>
    rcases h with ⟨rfl, hbits, hent, hu, hout, hm0, hm1⟩ |
      ⟨hent, hout, hr0, hm1⟩ | ⟨hent, hout, hm0, hr1⟩ | ⟨hbits, hent, hu, hbr⟩
    · -- AtInp -> enters m0 or m1
      rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
      rw [hemb.node_eq (.inl .inp)] at hw_out
      simp only [modHTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
      rcases hw_out with rfl | rfl
      · have hme := modRun_enter hemb0 hm0 hbits (outerPortsSafe_choice_left hemb houter (Or.inl hm1)) hu hws hu' hoth
        have hfr := hme.2
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hent
        have hout' : μ'.val (.inr (.inl (emb (.inl .out)))) = .inr (.inl (emb (.inl .m))) := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hout
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (hx (.inl .inp)) (fun u => hx (.inr (.inl u)))
        rcases hme.1 with hp1 | hd
        · exact Or.inr (Or.inl ⟨⟨.p1 v1 v1, rfl, Or.inr (Or.inl ⟨hent', hout', hp1, hm1'⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hd, hm1'⟩⟩, hframe⟩)
      · have hme := modRun_enter hemb1 hm1 hbits (outerPortsSafe_choice_right hemb houter (Or.inl hm0)) hu hws hu' hoth
        have hfr := hme.2
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hent
        have hout' : μ'.val (.inr (.inl (emb (.inl .out)))) = .inr (.inl (emb (.inl .m))) := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hout
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (hx (.inl .inp)) (fun u => hx (.inr (.inr u)))
        rcases hme.1 with hp1 | hd
        · exact Or.inr (Or.inl ⟨⟨.p1 v1 v1, rfl, Or.inr (Or.inr (Or.inl ⟨hent', hout', hm0', hp1⟩))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inr ⟨hm0', hd⟩⟩, hframe⟩)
    · -- InM0
      rcases ih0 (outerPortsSafe_choice_left hemb houter (Or.inl hm1)) hr0 with
        hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨v0', _, v1', heq, hsnd, hsp0, hbits', hu', _, _, hoth, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hent
        have hout' : μ'.val (.inr (.inl (emb (.inl .out)))) = .inr (.inl (emb (.inl .m))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hout
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
        cases mode' with
        | p1 v0' v1' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨.p1 v0' v1', rfl, Or.inr (Or.inl ⟨hent', hout', hr0', hm1'⟩)⟩, hframe⟩)
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inl ⟨⟨.dead v1', trivial, Or.inl ⟨hr0', hm1'⟩⟩, hframe⟩)
      · cases heq
        rw [hout] at hu' hoth
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hent
        have hm1' := modIdle_congr hm1 (fun y => hoth _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        exact Or.inr (Or.inl ⟨⟨.p1 v0 v1', rfl, Or.inr (Or.inr (Or.inr ⟨hbits', hent', hu', Or.inl ⟨hsnd, hsp0, hm1'⟩⟩))⟩,
          fun x hx _ => hoth x (hx (.inr (.inl (LowerModV.out m0)))) (hx (.inl .out)) (hx (.inl .m))⟩)
      · cases hbad
    · -- InM1
      rcases ih1 (outerPortsSafe_choice_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨v0', _, v1', heq, hsnd, hsp1, hbits', hu', _, _, hoth, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hent
        have hout' : μ'.val (.inr (.inl (emb (.inl .out)))) = .inr (.inl (emb (.inl .m))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hout
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb
        cases mode' with
        | p1 v0' v1' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨.p1 v0' v1', rfl, Or.inr (Or.inr (Or.inl ⟨hent', hout', hm0', hr1'⟩))⟩, hframe⟩)
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inl ⟨⟨.dead v1', trivial, Or.inr ⟨hm0', hr1'⟩⟩, hframe⟩)
      · cases heq
        rw [hout] at hu' hoth
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
          rw [hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hent
        have hm0' := modIdle_congr hm0 (fun x => hoth _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        exact Or.inr (Or.inl ⟨⟨.p1 v0 v1', rfl, Or.inr (Or.inr (Or.inr ⟨hbits', hent', hu', Or.inr ⟨hsnd, hm0', hsp1⟩⟩))⟩,
          fun x hx _ => hoth x (hx (.inr (.inr (LowerModV.out m1)))) (hx (.inl .out)) (hx (.inl .m))⟩)
      · cases hbad
    · -- AtM -> m grabs `ret`.
      rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', _, hws, _, hoth⟩
      rw [hemb.node_eq (.inl .m)] at hw_out
      simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
      rw [hw_out] at hmw hu' hws hoth
      have hne_ret_in : ∀ u : LowerModV (.choice m0 m1), u ≠ .inl .m →
          μ.val ret ≠ .inr (.inl (emb u)) → μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
        fun u hnm hmr => hoth _ (fun h => hnm (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (hemb.disj_ext u).2 hmr.symm
      have hret_mate_ne_ent : μ.val ret ≠ .inr (.inl (emb (.inl .ent))) := by
        intro hEq; exact hemb.caller_ne_ret (hent.symm.trans (by rw [← hEq, μ.prop]))
      have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = caller := by
        rw [hne_ret_in (.inl .ent) (fun h => ChoiceV.noConfusion (Sum.inl.inj h)) hret_mate_ne_ent]; exact hent
      have hbits' : AllBitsRest Φ v1 μ' :=
        allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (hret_ne_bit v b).symm (fun heq => by
            have h1 : μ.val (.inr (.inr ⟨v, b⟩)) = ret := by rw [heq, μ.prop]
            rw [hbits v b] at h1; exact hret_ne_bit v _ h1.symm))
      have hm_eq : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by rw [← hws, μ'.prop]
      have hsplit_eq : ∀ {M' : Prog Φ.qprefix.length} {emb' : LowerModV M' → LowerModV (lowerCompileProg Φ)}
          {c' r' : LowerCoreV Φ},
          ModEmbedded Φ M' emb' c' r' →
          (∀ x : LowerModV M', emb' x ≠ emb (.inl .m)) →
          (∀ x : LowerModV M', .inr (.inl (emb' x)) ≠ ret) →
          (∀ x : LowerModV M', μ.val (.inr (.inl (emb' x))) ≠ ret) →
          ∀ x : LowerModV M', μ'.val (.inr (.inl (emb' x))) = μ.val (.inr (.inl (emb' x))) := by
        intro M' emb' c' r' _ hnm hnr hmne x
        exact hoth _ (fun h => hnm x (Sum.inl.inj (Sum.inr.inj h))) (hnr x)
          (fun h => hmne x (by rw [h, μ.prop]))
      -- Every vertex in m0 or m1 has its mate inside m0 ∪ m1 ∪ {inp, out}, hence distinct from ret.
      have hne_ret_m0_idle : ModIdle Φ m0 (fun x => emb (.inr (.inl x))) (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ →
          ∀ x, μ.val (.inr (.inl (emb (.inr (.inl x))))) ≠ ret := by
        intro hm0 x heq
        rcases modIdle_closed hemb0 hm0 x with ⟨x', _, hx'⟩
        exact (hemb.disj_ext (.inr (.inl x'))).2 (hx'.symm.trans heq)
      have hne_ret_m1_idle : ModIdle Φ m1 (fun y => emb (.inr (.inr y))) (.inr (.inl (emb (.inl .inp)))) (.inr (.inl (emb (.inl .out)))) μ →
          ∀ y, μ.val (.inr (.inl (emb (.inr (.inr y))))) ≠ ret := by
        intro hm1 y heq
        rcases modIdle_closed hemb1 hm1 y with ⟨y', _, hy'⟩
        exact (hemb.disj_ext (.inr (.inr y'))).2 (hy'.symm.trans heq)
      -- For ModSplit, we use `modSplit_closed` (added below or proved inline).
      rcases hbr with ⟨hsnd, hsp0, hm1⟩ | ⟨hsnd, hm0, hsp1⟩
      · have hne_ret_m0 : ∀ x, μ.val (.inr (.inl (emb (.inr (.inl x))))) ≠ ret := by
          intro x heq
          have hcl := modSplit_closed hemb0 hsp0 x
          rcases hcl with ⟨x', hx'⟩ | hx' | hx'
          · exact (hemb.disj_ext (.inr (.inl x'))).2 (hx'.symm.trans heq)
          · exact (hemb.disj_ext (.inl .inp)).2 (hx'.symm.trans heq)
          · exact (hemb.disj_ext (.inl .out)).2 (hx'.symm.trans heq)
        exact Or.inr (Or.inr (Or.inl ⟨v0, v1, v1, rfl, Or.inl hsnd,
          ⟨hent', hm_eq, Or.inl ⟨modSplit_congr hsp0 (hsplit_eq hemb0 (fun _ h => Sum.noConfusion (hemb.inj h))
              (fun x => (hemb.disj_ext (.inr (.inl x))).2) hne_ret_m0),
            modIdle_congr hm1 (hsplit_eq hemb1 (fun _ h => Sum.noConfusion (hemb.inj h))
              (fun y => (hemb.disj_ext (.inr (.inr y))).2) (hne_ret_m1_idle hm1))⟩⟩,
          hbits', hu', hws, hmw, hoth, hu⟩))
      · have hne_ret_m1 : ∀ y, μ.val (.inr (.inl (emb (.inr (.inr y))))) ≠ ret := by
          intro y heq
          have hcl := modSplit_closed hemb1 hsp1 y
          rcases hcl with ⟨y', hy'⟩ | hy' | hy'
          · exact (hemb.disj_ext (.inr (.inr y'))).2 (hy'.symm.trans heq)
          · exact (hemb.disj_ext (.inl .inp)).2 (hy'.symm.trans heq)
          · exact (hemb.disj_ext (.inl .out)).2 (hy'.symm.trans heq)
        exact Or.inr (Or.inr (Or.inl ⟨v0, v1, v1, rfl, Or.inr hsnd,
          ⟨hent', hm_eq, Or.inr ⟨modIdle_congr hm0 (hsplit_eq hemb0 (fun _ h => Sum.noConfusion (hemb.inj h))
              (fun x => (hemb.disj_ext (.inr (.inl x))).2) (hne_ret_m0_idle hm0)),
            modSplit_congr hsp1 (hsplit_eq hemb1 (fun _ h => Sum.noConfusion (hemb.inj h))
              (fun y => (hemb.disj_ext (.inr (.inr y))).2) hne_ret_m1)⟩⟩,
          hbits', hu', hws, hmw, hoth, hu⟩))
  | p2 v1 =>
    rcases h with ⟨hbits, hu, hm, hbr⟩ | ⟨hent, hm, hr0, hm1⟩ | ⟨hent, hm, hm0, hr1⟩ | ⟨hbits, hent, hm, hu, hm0, hm1⟩
    · -- AtEnt -> ent grabs inp -> starts P2 of split branch (m0 or m1)
      rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
      rw [hemb.node_eq (.inl .ent)] at hw_out
      simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
      subst hw_out
      have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
        rw [← hws, μ'.prop]
      rcases hbr with ⟨hsp0, hm1⟩ | ⟨hm0, hsp1⟩
      · have hinp : μ.val (.inr (.inl (emb (.inl .inp)))) = .inr (.inl (emb (.inr (.inl (LowerModV.ent m0))))) := by
          have := modSplit_ent_eq hsp0; rw [← this, μ.prop]
        rw [hinp] at hu' hoth
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hoth _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hm
        have hbits' : AllBitsRest Φ v1 μ' :=
          allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
            (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
        have hm1' := modIdle_congr hm1 (fun y => hoth _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have houter' : OuterPortsSafe Φ emb μ' :=
          outerPortsSafe_congr houter (fun m hm' => hoth _ (fun h => hm' (.inl .ent) (Sum.inl.inj (Sum.inr.inj h)))
            (fun h => hm' (.inl .inp) (Sum.inl.inj (Sum.inr.inj h)))
            (fun h => hm' (.inr (.inl (LowerModV.ent m0))) (Sum.inl.inj (Sum.inr.inj h))))
        have hr0' := modRun_p2_enter hsp0 hbits' (outerPortsSafe_choice_left hemb houter' (Or.inl hm1')) hu'
          (fun x hx => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => hx (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))))
        exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inr (Or.inl ⟨hent', hm', hr0', hm1'⟩)⟩,
          fun x hx _ => hoth x (hx (.inl .ent)) (hx (.inl .inp)) (hx (.inr (.inl (LowerModV.ent m0))))⟩)
      · have hinp : μ.val (.inr (.inl (emb (.inl .inp)))) = .inr (.inl (emb (.inr (.inr (LowerModV.ent m1))))) := by
          have := modSplit_ent_eq hsp1; rw [← this, μ.prop]
        rw [hinp] at hu' hoth
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hoth _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hm
        have hbits' : AllBitsRest Φ v1 μ' :=
          allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
            (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hoth _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have houter' : OuterPortsSafe Φ emb μ' :=
          outerPortsSafe_congr houter (fun m hm' => hoth _ (fun h => hm' (.inl .ent) (Sum.inl.inj (Sum.inr.inj h)))
            (fun h => hm' (.inl .inp) (Sum.inl.inj (Sum.inr.inj h)))
            (fun h => hm' (.inr (.inr (LowerModV.ent m1))) (Sum.inl.inj (Sum.inr.inj h))))
        have hr1' := modRun_p2_enter hsp1 hbits' (outerPortsSafe_choice_right hemb houter' (Or.inl hm0')) hu'
          (fun y hy => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => hy (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))))
        exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inr (Or.inr (Or.inl ⟨hent', hm', hm0', hr1'⟩))⟩,
          fun x hx _ => hoth x (hx (.inl .ent)) (hx (.inl .inp)) (hx (.inr (.inr (LowerModV.ent m1))))⟩)
    · -- InM0 P2
      rcases ih0 (outerPortsSafe_choice_left hemb houter (Or.inl hm1)) hr0 with
        hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hm0', hbits', hu', hfr⟩
      · exact Or.inl hdead
      · have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hent
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hm
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v' => subst hok; exact Or.inr (Or.inl ⟨⟨.p2 v', rfl, Or.inr (Or.inl ⟨hent', hm', hr0', hm1'⟩)⟩, hframe⟩)
        | dead v' => exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hr0', hm1'⟩⟩, hframe⟩)
      · cases hbad
      · cases heq
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hent
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hm
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inr (Or.inr (Or.inr ⟨hbits', hent', hm', hu', hm0', hm1'⟩))⟩,
          fun x hx _ => hfr x (hx (.inl .out)) (fun u => hx (.inr (.inl u)))⟩)
    · -- InM1 P2
      rcases ih1 (outerPortsSafe_choice_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hm1', hbits', hu', hfr⟩
      · exact Or.inl hdead
      · have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hent
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hm
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v' => subst hok; exact Or.inr (Or.inl ⟨⟨.p2 v', rfl, Or.inr (Or.inr (Or.inl ⟨hent', hm', hm0', hr1'⟩))⟩, hframe⟩)
        | dead v' => exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr ⟨hm0', hr1'⟩⟩, hframe⟩)
      · cases hbad
      · cases heq
        have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hent
        have hm' : μ'.val (.inr (.inl (emb (.inl .m)))) = ret := by
          rw [hfr _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hm
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inr (Or.inr (Or.inr ⟨hbits', hent', hm', hu', hm0', hm1'⟩))⟩,
          fun x hx _ => hfr x (hx (.inl .out)) (fun u => hx (.inr (.inr u)))⟩)
    · -- AtOut -> out grabs m -> ret becomes single -> ModIdle.
      rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
      rw [hemb.node_eq (.inl .out)] at hw_out
      simp only [modHTNode, HTNode.outs, optToList, List.nil_append, List.mem_singleton] at hw_out
      subst hw_out
      rw [hm] at hu' hoth
      have hent' : μ'.val (.inr (.inl (emb (.inl .ent)))) = .inr (.inl (emb (.inl .inp))) := by
        rw [hoth _ (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => ChoiceV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (hemb.disj_ext (.inl .ent)).2]; exact hent
      have hbits' : AllBitsRest Φ v1 μ' :=
        allBitsRest_congr hbits (fun v b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun h => Sum.noConfusion (Sum.inr.inj h)) (hret_ne_bit v b).symm)
      have hm0' := modIdle_congr hm0 (fun x => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (hemb.disj_ext (.inr (.inl x))).2)
      have hm1' := modIdle_congr hm1 (fun y => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (hemb.disj_ext (.inr (.inr y))).2)
      exact Or.inr (Or.inr (Or.inr ⟨v1, rfl, ⟨hent', by rw [← hws, μ'.prop], hm0', hm1'⟩, hbits', hu',
        fun x hxr hx => hoth x (hx (.inl .out)) (hx (.inl .m)) hxr⟩))
  | dead v1 =>
    rcases h with ⟨hr0, hm1⟩ | ⟨hm0, hr1⟩
    · rcases ih0 (outerPortsSafe_choice_left hemb houter (Or.inl hm1)) hr0 with
        hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 _ => exact False.elim hok
        | dead v' =>
          have hm1' := modIdle_congr hm1 (fun y => hfr _
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hr0', hm1'⟩⟩,
            fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb⟩)
      · cases hbad
      · cases hbad
    · rcases ih1 (outerPortsSafe_choice_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 _ => exact False.elim hok
        | dead v' =>
          have hm0' := modIdle_congr hm0 (fun x => hfr _
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr ⟨hm0', hr1'⟩⟩,
            fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb⟩)
      · cases hbad
      · cases hbad

/-- Helper: `ModRun` step for `.seq2 m0 m1`. -/
theorem modRun_step_seq2 {Φ : QBF} {m0 m1 : Prog Φ.qprefix.length}
    {emb : LowerModV (.seq2 m0 m1) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.seq2 m0 m1) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (ih0 : ∀ {mode0 : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inl x))) μ →
      ModRun Φ m0 (fun x => emb (.inr (.inl x)))
        (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) mode0 μ →
      ModStepResult Φ m0 (fun x => emb (.inr (.inl x)))
        (.inr (.inl (emb (.inl (.logic .E))))) (.inr (.inl (emb (.inl (.logic .O))))) mode0 μ μ')
    (ih1 : ∀ {mode1 : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun y => emb (.inr (.inr y))) μ →
      ModRun Φ m1 (fun y => emb (.inr (.inr y)))
        (.inr (.inl (emb (.inl (.logic .B))))) ret mode1 μ →
      ModStepResult Φ m1 (fun y => emb (.inr (.inr y)))
        (.inr (.inl (emb (.inl (.logic .B))))) ret mode1 μ μ')
    (h : ModRun Φ (.seq2 m0 m1) emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.seq2 m0 m1) emb caller ret mode μ μ' := by
  have hembC := modEmbedded_seq2_call hemb
  have hemb0 := modEmbedded_seq2_left hemb
  have hemb1 := modEmbedded_seq2_right hemb
  cases mode with
  | p1 v0 v1 =>
    rcases h with ⟨rfl, hbits, ⟨st, u, hc, hph, htok⟩, hm0, hm1⟩ |
      ⟨⟨st, hc, hph⟩, hr0, hm1⟩ |
      ⟨hsnd0, hbits, ⟨st, u, hc, hph, htok⟩, hsp0, hm1⟩ |
      ⟨hsnd0, ⟨st, hc, hph⟩, hr0, hm1⟩ |
      ⟨hsnd0, hbits, ⟨st, u, hc, hph, htok⟩, hm0, hm1⟩ |
      ⟨⟨st, hc, hph⟩, hm0, val1, hsnd0, hr1⟩
    · -- CPreP1
      have hcs : callCalleeStat st = .quiet := (callCalleeStat_of_live hc.1).1 hph
      rcases callV_step_quiet hembC hc htok hcs (Or.inl hph) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hph', hc', huE, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
      · exact Or.inl hdead
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hm1' := modIdle_congr hm1 (fun y => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (fun c => hx (.inl c))
        rw [hph] at hok
        cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨.p1 v1 v1, rfl, Or.inl ⟨rfl, hbits', ⟨st', u', hc', hp', htok'⟩, hm0', hm1'⟩⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inl hm1', Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hm0'⟩⟩⟩, hframe⟩)
      · rw [hph] at hbad; cases hbad
      · rcases hph' with ⟨_, hp1'⟩ | ⟨hbad, _⟩
        · have hme := modRun_enter hemb0 hm0 hbits (outerPortsSafe_seq2_left hemb houter (Or.inl hm1)) huE hgrab hu' hoth
          have hm1' := modIdle_congr hm1 (fun y => hme.2 _
            (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
            fun x hx _ => hme.2 x (hx (.inl (.logic .E))) (fun u => hx (.inr (.inl u)))
          rcases hme.1 with hp1 | hd
          · exact Or.inr (Or.inl ⟨⟨.p1 v1 v1, rfl, Or.inr (Or.inl ⟨⟨_, hc', hp1'⟩, hp1, hm1'⟩)⟩, hframe⟩)
          · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inr (Or.inr hd)))⟩⟩, hframe⟩)
        · rw [hph] at hbad; cases hbad
      · rw [hph] at hbad; cases hbad
    · -- CWaitP1
      rcases ih0 (outerPortsSafe_seq2_left hemb houter (Or.inl hm1)) hr0 with
        hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨v0', _, v1', heq, hsnd0, hsp0, hbits', hu', hgrab, _, hoth, huOut⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := callAt_congr hc htok (fun c => hfr _
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
        cases mode' with
        | p1 v0' v1' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨.p1 v0' v1', rfl, Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hr0', hm1'⟩)⟩, hframe⟩)
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inl ⟨⟨.dead v1', trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inr (Or.inr hr0')))⟩⟩, hframe⟩)
      · cases heq
        have hretC := callV_retP1 hembC hc (Or.inl hph) huOut hgrab hu' hoth
        have hm1' := modIdle_congr hm1 (fun y => hretC.2.2.2.2.2 _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hretC.2.2.2.2.2 x (hx (.inr (.inl (LowerModV.out m0)))) (fun c => hx (.inl c))
        rcases hretC.2.2.2.1 hph with hlive | hdead
        · exact Or.inr (Or.inl ⟨⟨.p1 v0 v1', rfl, Or.inr (Or.inr (Or.inl ⟨hsnd0, hbits', ⟨_, .o0, hretC.1, hlive, hretC.2.1⟩, hsp0, hm1'⟩))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1', trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inl ⟨hbits', ⟨_, .o0, hretC.1, hdead, hretC.2.2.1, hretC.2.1⟩, hsp0⟩))⟩⟩, hframe⟩)
      · cases hbad
    · -- CPreP2
      have hcs : callCalleeStat st = .returned := (callCalleeStat_of_live hc.1).2.1 hph
      rcases callV_step_returned hembC hc htok hcs (Or.inl hph) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨st2, hc2, hph2, huEnt, hfr⟩
      · exact Or.inl hdead
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hsp0' := modSplit_congr hsp0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hm1' := modIdle_congr hm1 (fun y => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (fun c => hx (.inl c))
        rw [hph] at hok
        cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨.p1 v0 v1, rfl, Or.inr (Or.inr (Or.inl ⟨hsnd0, hbits', ⟨st', u', hc', hp', htok'⟩, hsp0', hm1'⟩))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hsp0'⟩))⟩⟩, hframe⟩)
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have houter' : OuterPortsSafe Φ emb μ' :=
          outerPortsSafe_congr houter (fun m hm' => hfr _
            (fun h => hm' (.inr (.inl (LowerModV.ent m0))) (Sum.inl.inj (Sum.inr.inj h)))
            (fun c h => hm' (.inl c) (Sum.inl.inj (Sum.inr.inj h))))
        have hr0' := modRun_p2_enter hsp0 hbits' (outerPortsSafe_seq2_left hemb houter' (Or.inl hm1')) huEnt
          (fun x hx => hfr _ (fun h => hx (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (hx (.inr (.inl (LowerModV.ent m0)))) (fun c => hx (.inl c))
        rcases hph2 with ⟨_, hlive | hdead⟩ | ⟨hbad, _⟩
        · exact Or.inr (Or.inl ⟨⟨.p1 v0 v1, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd0, ⟨st2, hc2, hlive⟩, hr0', hm1'⟩)))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hc2, hdead⟩, hr0'⟩)))⟩⟩, hframe⟩)
        · rw [hph] at hbad; cases hbad
    · -- CWaitP2
      rcases ih0 (outerPortsSafe_seq2_left hemb houter (Or.inl hm1)) hr0 with
        hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hm0', hbits', huO, hfr⟩
      · exact Or.inl hdead
      · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := callAt_congr hc htok (fun c => hfr _
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨.p1 v0 v', rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd0, ⟨st, hc', hph⟩, hr0', hm1'⟩)))⟩, hframe⟩)
        | dead v' =>
          exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨Or.inl hm1', Or.inr (Or.inr (Or.inr (Or.inr hr0')))⟩⟩, hframe⟩)
      · cases hbad
      · cases heq
        have ⟨hc', htok', hcs', hlive_or_dead, _⟩ := callAt_retP2 hc (Or.inl hph) huO
          (fun u hu => hfr _ (fun h => hu (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hm1' := modIdle_congr hm1 (fun y => hfr _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (hx (.inl (.logic .O))) (fun u => hx (.inr (.inl u)))
        exact Or.inr (Or.inl ⟨⟨.p1 v0 v1, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd0, hbits', ⟨_, .O, hc', hlive_or_dead hph, htok'⟩, hm0', hm1'⟩))))⟩, hframe⟩)
    · -- CPostP2
      have hcs : callCalleeStat st = .quiet := (callCalleeStat_of_live hc.1).2.2 hph
      rcases callV_step_quiet hembC hc htok hcs (Or.inr (Or.inl hph)) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hbad, _⟩ | ⟨_, hret', hc', huB, hu', hgrab, _, hoth⟩
      · exact Or.inl hdead
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hm1' := modIdle_congr hm1 (fun y => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (fun c => hx (.inl c))
        rw [hph] at hok
        cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨.p1 v0 v1, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd0, hbits', ⟨st', u', hc', hp', htok'⟩, hm0', hm1'⟩))))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inl hm1', Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hm0'⟩⟩⟩, hframe⟩)
      · rw [hph] at hbad; cases hbad
      · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hph] at h1; cases h1)
      · have hme := modRun_enter hemb1 hm1 hbits (outerPortsSafe_seq2_right hemb houter (Or.inl hm0)) huB hgrab hu' hoth
        have hm0' := modIdle_congr hm0 (fun x => hme.2 _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hme.2 x (hx (.inl (.logic .B))) (fun u => hx (.inr (.inr u)))
        rcases hme.1 with hp1 | hd
        · exact Or.inr (Or.inl ⟨⟨.p1 v0 v1, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨_, hc', hret'⟩, hm0', v1, hsnd0, hp1⟩))))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inr ⟨⟨_, hc', Or.inr (Or.inr hret')⟩, hm0', hd⟩⟩, hframe⟩)
    · -- InM1
      rcases ih1 (outerPortsSafe_seq2_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨v1', _, v2', heq, hsnd1, hsp1, hbits', hu', hgrab, hmw, hoth, huOut⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have htok := callTok_none_of_idle_or_ret hc.1 (Or.inr (Or.inr hph))
        have hc' := callAt_congr hc htok (fun c => hfr _
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb
        cases mode' with
        | p1 v1' v2' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨.p1 v0 v2', rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨st, hc', hph⟩, hm0', v1', hsnd0, hr1'⟩))))⟩, hframe⟩)
        | p2 _ => exact False.elim hok
        | dead v2' =>
          exact Or.inr (Or.inl ⟨⟨.dead v2', trivial, Or.inr ⟨⟨st, hc', Or.inr (Or.inr hph)⟩, hm0', hr1'⟩⟩, hframe⟩)
      · cases heq
        have htok := callTok_none_of_idle_or_ret hc.1 (Or.inr (Or.inr hph))
        have hne_ret_c : ∀ u : CallV, μ.val (.inr (.inl (emb (.inl u)))) ≠ ret := by
          intro u heq'
          rcases callAt_ret_closed hc hph u with ⟨u', hu'⟩ | hu' | hu'
          · exact (hemb.disj_ext (.inl u')).2 (hu'.symm.trans heq')
          · exact hemb.caller_ne_ret (hu'.symm.trans heq')
          · exact (hemb.disj_ext (.inr (.inr (LowerModV.ent m1)))).2 (hu'.symm.trans heq')
        have hc' := callAt_congr hc htok (fun c => hoth _
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (hemb.disj_ext (.inl c)).2 (fun h => hne_ret_c c (by rw [h, μ.prop])))
        have hne_ret_m0 : ∀ x : LowerModV m0, μ.val (.inr (.inl (emb (.inr (.inl x))))) ≠ ret := by
          intro x heq'
          rcases modIdle_closed hemb0 hm0 x with ⟨x', _, hx'⟩
          exact (hemb.disj_ext (.inr (.inl x'))).2 (hx'.symm.trans heq')
        have hm0' := modIdle_congr hm0 (fun x => hoth _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (hemb.disj_ext (.inr (.inl x))).2 (fun h => hne_ret_m0 x (by rw [h, μ.prop])))
        exact Or.inr (Or.inr (Or.inl ⟨v0, v1, v2', rfl, ⟨val1, hsnd0, hsnd1⟩, ⟨⟨st, hc', hph⟩, hm0', hsp1⟩,
          hbits', hu', hgrab, hmw, hoth, huOut⟩))
      · cases hbad
  | p2 v1 =>
    rcases h with ⟨hbits, ⟨st, u, hc, hph, htok⟩, hm0, hsp1⟩ | ⟨⟨st, hc, hph⟩, hm0, hr1⟩
    · -- CUnwind
      have hcs : callCalleeStat st = .quiet := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.2.1
      rcases callV_step_quiet hembC hc htok hcs (Or.inr (Or.inr (Or.inl hph))) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨_, ⟨st', hc', hph'⟩, hu1, hfr⟩ |
        ⟨hbad, _⟩ | ⟨hbad, _⟩
      · exact Or.inl hdead
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hsp1' := modSplit_congr hsp1 (fun y => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx _ => hfr x (fun c => hx (.inl c))
        rw [hph] at hok
        cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inl ⟨hbits', ⟨st', u', hc', hp', htok'⟩, hm0', hsp1'⟩⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨Or.inr hsp1', Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hm0'⟩⟩⟩, hframe⟩)
      · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have houter' : OuterPortsSafe Φ emb μ' :=
          outerPortsSafe_congr houter (fun m hm' => hfr _
            (fun h => hm' (.inr (.inr (LowerModV.ent m1))) (Sum.inl.inj (Sum.inr.inj h)))
            (fun c h => hm' (.inl c) (Sum.inl.inj (Sum.inr.inj h))))
        have hr1' := modRun_p2_enter hsp1 hbits' (outerPortsSafe_seq2_right hemb houter' (Or.inl hm0')) hu1
          (fun y hy => hfr _ (fun h => hy (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        exact Or.inr (Or.inl ⟨⟨.p2 v1, rfl, Or.inr ⟨⟨st', hc', hph'⟩, hm0', hr1'⟩⟩,
          fun x hx _ => hfr x (hx (.inr (.inr (LowerModV.ent m1)))) (fun c => hx (.inl c))⟩)
      · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hph] at h1; cases h1)
      · rw [hph] at hbad; cases hbad
    · -- InM1 P2
      rcases ih1 (outerPortsSafe_seq2_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hm1', hbits', huRet, hfr⟩
      · exact Or.inl hdead
      · have htok := callTok_none_of_idle_or_ret hc.1 (by rcases hph with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
        have hc' := callAt_congr hc htok (fun c => hfr _
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hm0' := modIdle_congr hm0 (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
          fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v' => subst hok; exact Or.inr (Or.inl ⟨⟨.p2 v', rfl, Or.inr ⟨⟨st, hc', hph⟩, hm0', hr1'⟩⟩, hframe⟩)
        | dead v' => exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr ⟨⟨st, hc', by rcases hph with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩, hm0', hr1'⟩⟩, hframe⟩)
      · cases hbad
      · cases heq
        have htok := callTok_none_of_idle_or_ret hc.1 (by rcases hph with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
        have hc' := callAt_congr hc htok (fun c => hfr _ (hemb.disj_ext (.inl c)).2
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hm0' := modIdle_congr hm0 (fun x => hfr _ (hemb.disj_ext (.inr (.inl x))).2
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        exact Or.inr (Or.inr (Or.inr ⟨v1, rfl, ⟨⟨st, hc', hph⟩, hm0', hm1'⟩, hbits', huRet,
          fun x hxr hx => hfr x hxr (fun u => hx (.inr (.inr u)))⟩))
  | dead v1 =>
    rcases h with ⟨hm1, h0⟩ | ⟨⟨st, hc, hph⟩, hm0, hr1⟩
    · have keep_m1 (hfr : ∀ x, (∀ u : LowerModV m0, x ≠ .inr (.inl (emb (.inr (.inl u))))) →
          (∀ c : CallV, x ≠ .inr (.inl (emb (.inl c)))) →
          (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) :
          ModIdle Φ m1 (fun y => emb (.inr (.inr y))) (.inr (.inl (emb (.inl (.logic .B))))) ret μ' ∨
          ModSplit Φ m1 (fun y => emb (.inr (.inr y))) (.inr (.inl (emb (.inl (.logic .B))))) ret μ' := by
        have hag : ∀ y : LowerModV m1, μ'.val (.inr (.inl (emb (.inr (.inr y))))) = μ.val (.inr (.inl (emb (.inr (.inr y))))) :=
          fun y => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))
        rcases hm1 with h1 | h1
        · exact Or.inl (modIdle_congr h1 hag)
        · exact Or.inr (modSplit_congr h1 hag)
      rcases h0 with ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hm0⟩ |
        ⟨⟨st, hc, hph⟩, v0', hr0⟩ |
        ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hsp0⟩ |
        ⟨⟨st, hc, hph⟩, hr0⟩ | hr0
      · -- CDeadIdle
        rcases callV_step_quiet hembC hc htok hcs (Or.inr (Or.inr (Or.inr hph))) hstep with
          hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
          ⟨hph', hc', huE, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
        · exact Or.inl hdead
        · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hm0' := modIdle_congr hm0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          have hm1' := keep_m1 (fun x _ hc' _ => hfr x hc')
          rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
          exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hm0'⟩⟩⟩,
            fun x hx _ => hfr x (fun c => hx (.inl c))⟩)
        · rw [hph] at hbad; cases hbad
        · rcases hph' with ⟨hbad, _⟩ | ⟨_, hdw1⟩
          · rw [hph] at hbad; cases hbad
          · have hme := modRun_enter hemb0 hm0 hbits (outerPortsSafe_seq2_left hemb houter hm1) huE hgrab hu' hoth
            have hm1' := keep_m1 (fun x hx hc' _ => hme.2 x (hc' (.logic .E)) hx)
            have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
              fun x hx _ => hme.2 x (hx (.inl (.logic .E))) (fun u => hx (.inr (.inl u)))
            rcases hme.1 with hp1 | hd
            · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inr (Or.inl ⟨⟨_, hc', hdw1⟩, v1, hp1⟩)⟩⟩, hframe⟩)
            · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inr hd)))⟩⟩, hframe⟩)
        · rw [hph] at hbad; cases hbad
      · -- CDeadWaitP1
        rcases ih0 (outerPortsSafe_seq2_left hemb houter hm1) hr0 with
          hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, v1', heq, _, hsp0, hbits', hu', hgrab, _, hoth, huOut⟩ | ⟨_, hbad, _⟩
        · exact Or.inl hdead
        · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
          have hc' := callAt_congr hc htok (fun c => hfr _
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hm1' := keep_m1 (fun x hx _ hb => hfr x hx hb)
          have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
            fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
          cases mode' with
          | p1 v0'' v1'' =>
            exact Or.inr (Or.inl ⟨⟨.dead v1'', trivial, Or.inl ⟨hm1', Or.inr (Or.inl ⟨⟨st, hc', hph⟩, v0'', hr0'⟩)⟩⟩, hframe⟩)
          | p2 _ => exact False.elim hok
          | dead v1'' =>
            exact Or.inr (Or.inl ⟨⟨.dead v1'', trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inr hr0')))⟩⟩, hframe⟩)
        · cases heq
          have hretC := callV_retP1 hembC hc (Or.inr hph) huOut hgrab hu' hoth
          have hm1' := keep_m1 (fun x hx hc' _ => hretC.2.2.2.2.2 x (hx (LowerModV.out m0)) hc')
          exact Or.inr (Or.inl ⟨⟨.dead v1', trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inl ⟨hbits',
            ⟨_, .o0, hretC.1, hretC.2.2.2.2.1 hph, hretC.2.2.1, hretC.2.1⟩, hsp0⟩))⟩⟩,
            fun x hx _ => hretC.2.2.2.2.2 x (hx (.inr (.inl (LowerModV.out m0)))) (fun c => hx (.inl c))⟩)
        · cases hbad
      · -- CDeadSplit
        rcases callV_step_returned hembC hc htok hcs (Or.inr hph) hstep with
          hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨st2, hc2, hph2, huEnt, hfr⟩
        · exact Or.inl hdead
        · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hsp0' := modSplit_congr hsp0 (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          have hm1' := keep_m1 (fun x _ hc' _ => hfr x hc')
          rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
          exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hsp0'⟩))⟩⟩,
            fun x hx _ => hfr x (fun c => hx (.inl c))⟩)
        · have hbits' := allBitsRest_congr hbits (fun v b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hm1' := keep_m1 (fun x hx hc' _ => hfr x (hx (LowerModV.ent m0)) hc')
          have houter' : OuterPortsSafe Φ emb μ' :=
            outerPortsSafe_congr houter (fun m hm' => hfr _
              (fun h => hm' (.inr (.inl (LowerModV.ent m0))) (Sum.inl.inj (Sum.inr.inj h)))
              (fun c h => hm' (.inl c) (Sum.inl.inj (Sum.inr.inj h))))
          have hr0' := modRun_p2_enter hsp0 hbits' (outerPortsSafe_seq2_left hemb houter' hm1') huEnt
            (fun x hx => hfr _ (fun h => hx (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
              (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          rcases hph2 with ⟨hbad, _⟩ | ⟨_, hdw2⟩
          · rw [hph] at hbad; cases hbad
          · exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hc2, hdw2⟩, hr0'⟩)))⟩⟩,
              fun x hx _ => hfr x (hx (.inr (.inl (LowerModV.ent m0)))) (fun c => hx (.inl c))⟩)
      · -- CDeadWaitP2
        rcases ih0 (outerPortsSafe_seq2_left hemb houter hm1) hr0 with
          hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hm0', hbits', huO, hfr⟩
        · exact Or.inl hdead
        · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
          have hc' := callAt_congr hc htok (fun c => hfr _
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hm1' := keep_m1 (fun x hx _ hb => hfr x hx hb)
          have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v b, x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
            fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb
          cases mode' with
          | p1 _ _ => exact False.elim hok
          | p2 v' => exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hr0'⟩)))⟩⟩, hframe⟩)
          | dead v' => exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inr hr0')))⟩⟩, hframe⟩)
        · cases hbad
        · cases heq
          have ⟨hc', htok', hcs', _, hdw⟩ := callAt_retP2 hc (Or.inr hph) huO
            (fun u hu => hfr _ (fun h => hu (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
              (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          have hm1' := keep_m1 (fun x hx hc' _ => hfr x (hc' (.logic .O)) hx)
          exact Or.inr (Or.inl ⟨⟨.dead v1, trivial, Or.inl ⟨hm1', Or.inl ⟨hbits', ⟨_, .O, hc', hdw hph, hcs', htok'⟩, hm0'⟩⟩⟩,
            fun x hx _ => hfr x (hx (.inl (.logic .O))) (fun u => hx (.inr (.inl u)))⟩)
      · -- M0Dead
        rcases ih0 (outerPortsSafe_seq2_left hemb houter hm1) hr0 with
          hdead | ⟨⟨mode', hok, hr0'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, hbad, _⟩
        · exact Or.inl hdead
        · cases mode' with
          | p1 _ _ => exact False.elim hok
          | p2 _ => exact False.elim hok
          | dead v' =>
            have hm1' := keep_m1 (fun x hx _ hb => hfr x hx hb)
            exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hm1', Or.inr (Or.inr (Or.inr (Or.inr hr0')))⟩⟩,
              fun x hx hb => hfr x (fun u => hx (.inr (.inl u))) hb⟩)
        · cases hbad
        · cases hbad
    · -- M1Dead
      rcases ih1 (outerPortsSafe_seq2_right hemb houter (Or.inl hm0)) hr1 with
        hdead | ⟨⟨mode', hok, hr1'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 _ => exact False.elim hok
        | dead v' =>
          have htok := callTok_none_of_idle_or_ret hc.1 hph
          have hc' := callAt_congr hc htok (fun c => hfr _
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          have hm0' := modIdle_congr hm0 (fun x => hfr _
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
          exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr ⟨⟨st, hc', hph⟩, hm0', hr1'⟩⟩,
            fun x hx hb => hfr x (fun u => hx (.inr (.inr u))) hb⟩)
      · cases hbad
      · cases hbad

/-! ### Section 3b: `ForallSub` step helpers and `modRun_step_forallVar` -/

/-- Transparent abbreviation for `subP1` inside `ModRun (.forallVar ...)`. -/
abbrev ForallSubP1 {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (which : Bool)
    (v0 v1 : Fin Φ.qprefix.length → Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  let embB : LowerModV body → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr (.inr x)))
  let cbE : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))
  let cbO : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))
  let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
  μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (cIdx, .logic .E))))) ∧
  ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .di)))) ∧
     μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
     (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
     ModIdle Φ body embB cbE cbO μ) ∨
   (μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
     (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
     ((v1 = v0 ∧ AllBitsRest Φ v1 μ ∧
       (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
       ModIdle Φ body embB cbE cbO μ) ∨
      ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP1) ∧
       ModRun Φ body embB cbE cbO (.p1 v0 v1) μ) ∨
      (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
       (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
       ModSplit Φ body embB cbE cbO μ) ∨
      (LowerModSound body v0 v1 ∧
       (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveWaitP2) ∧
       ModRun Φ body embB cbE cbO (.p2 v1) μ) ∨
      (LowerModSound body v0 v1 ∧ AllBitsRest Φ v1 μ ∧
       (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
       ModIdle Φ body embB cbE cbO μ))) ∨
   (LowerModSound body v0 v1 ∧
     μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
     μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
     (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
     ModIdle Φ body embB cbE cbO μ ∧
     ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .bi)))) ∧
       (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
       (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
       Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
       Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
      (RawCallP1 Φ v .r0 s0 (fun u => emb (.inr (.inl (.p0, u)))) (fun r => emb (.inr (.inr (.inl (.p0, r)))))
         (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) v1 μ ∧
       (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
       Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ) ∨
      (RawCallP1 Φ v .r1 s1 (fun u => emb (.inr (.inl (.p1, u)))) (fun r => emb (.inr (.inr (.inl (.p1, r)))))
         (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) v1 μ ∧
       (∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
       Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ))))

/-- Transparent abbreviation for `subP2` inside `ModRun (.forallVar ...)`. -/
abbrev ForallSubP2 {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (which : Bool)
    (v1 : Fin Φ.qprefix.length → Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  let embB : LowerModV body → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr (.inr x)))
  let cbE : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))
  let cbO : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))
  let pIdx := if which then ForallCallIdx.p1 else ForallCallIdx.p0
  let oIdx := if which then ForallCallIdx.p0 else ForallCallIdx.p1
  let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
  ModIdle Φ body embB cbE cbO μ ∧
  (∃ st, ForallCallAt emb caller ret oIdx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
  Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p0 else .p1, r))))) μ ∧
  ((AllBitsRest Φ v1 μ ∧ HTUniqueAt μ (.inr (.inl (emb (.inl .de)))) ∧
     μ.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) ∧
     μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
     μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
     (∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveReturned) ∧
     (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
   (AllBitsRest Φ v1 μ ∧
     μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
     μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) ∧
     μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
     (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .liveUnwind ∧ callTok st = some (.logic u)) ∧
     (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
   (AllBitsRest Φ v1 μ ∧
     μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
     HTUniqueAt μ (.inr (.inl (emb (.inl .be)))) ∧
     μ.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (pIdx, .logic .A))))) ∧
     (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     (∃ st, ForallCallAt emb caller ret pIdx st μ ∧ callPhase st = .liveReturned) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r))))) μ) ∨
   (μ.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) ∧
     μ.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
     (∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
     RawCallP2 Φ v (if which then .r1 else .r0) (if which then s1 else s0)
       (fun u => emb (.inr (.inl (pIdx, u))))
       (fun r => emb (.inr (.inr (.inl (if which then .p1 else .p0, r)))))
       (.inr (.inl (emb (.inl .bi))))
       (.inr (.inl (emb (.inr (.inl (cIdx, .logic .O)))))) v1 μ))

/-- Transparent abbreviation for dead states inside `ForallSub` (`cb`, `body`, `p0`, `p1`). -/
abbrev ForallSubDead {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (val : Fin Φ.qprefix.length → Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  let embB : LowerModV body → LowerModV (lowerCompileProg Φ) := fun x => emb (.inr (.inr (.inr x)))
  let cbE : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .E)))))
  let cbO : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))
  ((∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
   (∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
   Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
   Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
   ((AllBitsRest Φ val μ ∧
     (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧ callTok st = some (.logic u)) ∧
     ModIdle Φ body embB cbE cbO μ) ∨
    ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadWaitP1) ∧ ∃ v0', ModRun Φ body embB cbE cbO (.p1 v0' val) μ) ∨
    (AllBitsRest Φ val μ ∧
     (∃ st u, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧ callTok st = some (.logic u)) ∧
     ModSplit Φ body embB cbE cbO μ) ∨
    ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ callPhase st = .deadWaitP2) ∧ ModRun Φ body embB cbE cbO (.p2 val) μ) ∨
    ModRun Φ body embB cbE cbO (.dead val) μ)) ∨
  ((∃ st, ForallCallAt emb caller ret .cb st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
   ModIdle Φ body embB cbE cbO μ ∧
   (((∃ st, ForallCallAt emb caller ret .p1 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ ∧
     RawCallDead Φ v .r0 s0 (fun u => emb (.inr (.inl (.p0, u)))) (fun r => emb (.inr (.inr (.inl (.p0, r)))))
       (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) val μ) ∨
    ((∃ st, ForallCallAt emb caller ret .p0 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
     Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ ∧
     RawCallDead Φ v .r1 s1 (fun u => emb (.inr (.inl (.p1, u)))) (fun r => emb (.inr (.inr (.inl (.p1, r)))))
       (.inr (.inl (emb (.inl .bi)))) (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) val μ)))

/-- Enter `ForallSubIdle` from `c1.E` (`which = false`) or `c3.E` (`which = true`). -/
theorem forallSub_enter {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {v0 : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (hsub : ForallSubIdle emb caller ret μ)
    (hbits : AllBitsRest Φ v0 μ)
    (hgrab : μ'.val (.inr (.inl (emb (.inl .de)))) =
      .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))))
    (hu' : HTUniqueAt μ' (μ.val (.inr (.inl (emb (.inl .de))))))
    (hoth : ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) →
      x ≠ .inr (.inl (emb (.inl .de))) → x ≠ μ.val (.inr (.inl (emb (.inl .de)))) → μ'.val x = μ.val x) :
    ForallSubP1 emb caller ret which v0 v0 μ' ∧
    (∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) →
      x ≠ .inr (.inl (emb (.inl .de))) → x ≠ .inr (.inl (emb (.inl .di))) → μ'.val x = μ.val x) := by
  rcases hsub with ⟨hde, hbe, ⟨scb, hccb, hpcb⟩, ⟨sp0, hcp0, hpp0⟩, ⟨sp1, hcp1, hpp1⟩, hr0, hr1, hbd⟩
  rw [hde] at hu' hoth
  have hfr : ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) →
      x ≠ .inr (.inl (emb (.inl .de))) → x ≠ .inr (.inl (emb (.inl .di))) → μ'.val x = μ.val x := hoth
  have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
    (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
  have hne_call (idx : ForallCallIdx) (h1 : idx ≠ .c1) (h3 : idx ≠ .c3) (u : CallV) :
      μ'.val (.inr (.inl (emb (.inr (.inl (idx, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (idx, u)))))) :=
    hfr _ (fun h => by
      have hi := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1
      cases which <;> simp at hi <;> [exact h1 hi; exact h3 hi])
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
  refine ⟨⟨hgrab, Or.inl ⟨rfl, hbits', hu',
    by rw [hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hbe,
    ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (by rcases hpcb with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      (hne_call .cb (by decide) (by decide)), hpcb⟩,
    ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      (hne_call .p0 (by decide) (by decide)), hpp0⟩,
    ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      (hne_call .p1 (by decide) (by decide)), hpp1⟩,
    raw4Rest_congr hr0 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))),
    raw4Rest_congr hr1 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))),
    modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))⟩⟩, hfr⟩

/-- Start Phase 2 on `ForallSubSplit` when `de` becomes uniquely single. -/
theorem forallSub_p2_enter {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {v1 : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hsub : ForallSubSplit emb caller ret which μ)
    (hbits : AllBitsRest Φ v1 μ')
    (hu : HTUniqueAt μ' (.inr (.inl (emb (.inl .de)))))
    (hctrl : ∀ c : ForallCtrlV, c ≠ .de → μ'.val (.inr (.inl (emb (.inl c)))) = μ.val (.inr (.inl (emb (.inl c)))))
    (hcb : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.cb, u)))))))
    (hp0c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p0, u)))))))
    (hp1c : ∀ u : CallV, μ'.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.p1, u)))))))
    (hp0r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))))
    (hp1r : ∀ r : Raw4V, μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))))
    (hbody : ∀ x : LowerModV body, μ'.val (.inr (.inl (emb (.inr (.inr (.inr x)))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inr x))))))) :
    ForallSubP2 emb caller ret which v1 μ' := by
  rcases hsub with ⟨_, hdi, hbe, hbi, ⟨scb, hccb, hpcb⟩, ⟨sp0, hcp0, hpp0⟩, ⟨sp1, hcp1, hpp1⟩, hr0, hr1, hbd⟩
  have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
    ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb))) hcb, hpcb⟩
  have hbd' := modIdle_congr hbd hbody
  have hr0' := raw4Rest_congr hr0 hp0r
  have hr1' := raw4Rest_congr hr1 hp1r
  cases which <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbi hpp0 hpp1 ⊢
  · exact ⟨hbd',
      ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hp1c, hpp1⟩,
      hr1',
      Or.inl ⟨hbits, hu, by rw [hctrl .di (by decide)]; exact hdi, by rw [hctrl .be (by decide)]; exact hbe,
        by rw [hctrl .bi (by decide)]; exact hbi, hcb',
        ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (Or.inr (Or.inr hpp0))) hp0c, hpp0⟩, hr0'⟩⟩
  · exact ⟨hbd',
      ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h))) hp0c, hpp0⟩,
      hr0',
      Or.inl ⟨hbits, hu, by rw [hctrl .di (by decide)]; exact hdi, by rw [hctrl .be (by decide)]; exact hbe,
        by rw [hctrl .bi (by decide)]; exact hbi, hcb',
        ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (Or.inr (Or.inr hpp1))) hp1c, hpp1⟩, hr1'⟩⟩

/-- Predicate: vertex `x` is outside `ForallSub` (`ctrl`, `cb`, `p0`, `p1`, `raw p0/p1`, `body`) and outside bits. -/
def OutsideForallSub {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (x : LowerCoreV Φ) : Prop :=
  (∀ c : ForallCtrlV, x ≠ .inr (.inl (emb (.inl c)))) ∧
  (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (.cb, u)))))) ∧
  (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (.p0, u)))))) ∧
  (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (.p1, u)))))) ∧
  (∀ r : Raw4V, x ≠ .inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) ∧
  (∀ r : Raw4V, x ≠ .inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) ∧
  (∀ y : LowerModV body, x ≠ .inr (.inl (emb (.inr (.inr (.inr y)))))) ∧
  (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩))

/-- Step `ForallSubP1` by one `HTStep`. -/
theorem forallSubP1_step {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {v0 v1 : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hc2 : ∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hc4 : ∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hr2 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ)
    (hr3 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ)
    (hothO : ∃ st, ForallCallAt emb caller ret (if which then .c1 else .c3) st μ ∧
      (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ForallSubP1 emb caller ret which v0 v1 μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    ((∃ v1', ForallSubP1 emb caller ret which v0 v1' μ') ∧
      ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    ((∃ v1', ForallSubDead emb caller ret v1' μ') ∧
      ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    (LowerModSound body v0 v1 ∧ v1 v = which ∧
      ForallSubSplit emb caller ret which μ' ∧
      AllBitsRest Φ v1 μ' ∧
      HTUniqueAt μ' (μ.val (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O))))))) ∧
      μ'.val (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O)))))) =
        .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))) ∧
      HTUniqueAt μ (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B)))))) ∧
      ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))) →
        x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O))))) →
        x ≠ μ.val (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O)))))) →
        μ'.val x = μ.val x) := by
  have hembB := modEmbedded_forall_body hemb
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have hraw_all := modEmbedded_forall_raw hemb
  have lift2 {idx : ForallCallIdx}
      (hp : ∃ st, ForallCallAt emb caller ret idx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
      ∃ st, ForallCallAt emb caller ret idx st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
    rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  rcases h with ⟨hde, hsub⟩
  rcases hsub with ⟨rfl, hbits, hu, hbe, ⟨scb, hccb, hpcb⟩, hp0, hp1, hr0, hr1, hbd⟩ |
    ⟨hbe, hp0, hp1, hr0, hr1, hcb⟩ |
    ⟨hsndB, hdi, hbe, ⟨scb, hccb, hpcb⟩, hbd, hbi⟩
  · -- AtDi -> enters cb
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq (.inl .di)] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    have hce := callV_enter (hc_call .cb) hccb hpcb hu hws hu' hoth
    have hfr := hce.2.2.2.2.2
    have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
      (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
    have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
      rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
    have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by
      rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
    have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
      rcases hp0 with ⟨s, hc, hp⟩
      exact ⟨s, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp⟩
    have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
      rcases hp1 with ⟨s, hc, hp⟩
      exact ⟨s, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp⟩
    have hr0' := raw4Rest_congr hr0 (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hr1' := raw4Rest_congr hr1 (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hbd' := modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
      fun x hx => hfr x (hx.1 .di) hx.2.1
    have lift2' {idx : ForallCallIdx}
        (hp : ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
      rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    rcases hpcb with hcl | hdi_cb
    · rcases hce.2.2.2.1 hcl with hlive | hdead
      · exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inl ⟨hbe', hp0', hp1', hr0', hr1',
          Or.inl ⟨rfl, hbits', ⟨_, .x0, hce.1, hlive, hce.2.1⟩, hbd'⟩⟩)⟩, hframe⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hp0', lift2' hp1', hr0', hr1',
          Or.inl ⟨hbits', ⟨_, .x0, hce.1, hdead, hce.2.2.1, hce.2.1⟩, hbd'⟩⟩⟩, hframe⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hp0', lift2' hp1', hr0', hr1',
        Or.inl ⟨hbits', ⟨_, .x0, hce.1, hce.2.2.2.2.1 hdi_cb, hce.2.2.1, hce.2.1⟩, hbd'⟩⟩⟩, hframe⟩))
  · -- InCb (5 sub-cases: PreP1, WaitP1, PreP2, WaitP2, PostP2)
    have houterB : OuterPortsSafe Φ (M := body) (fun x => emb (.inr (.inr (.inr x)))) μ :=
      outerPortsSafe_forall_body hemb houter (fun ridx => by
        cases ridx
        · exact ⟨lift2 hp0, hr0⟩
        · exact ⟨lift2 hp1, hr1⟩
        · exact ⟨hc2, hr2⟩
        · exact ⟨hc4, hr3⟩)
    have keep_p01 (hfr : ∀ x,
        (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (.cb, u)))))) →
        (∀ y : LowerModV body, x ≠ .inr (.inl (emb (.inr (.inr (.inr y)))))) →
        (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x) :
        μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) ∧
        μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) ∧
        (∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
        (∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ' ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ' := by
      have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
        rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hde
      have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by
        rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hbe
      have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
        rcases hp0 with ⟨s, hc, hp⟩
        exact ⟨s, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))), hp⟩
      have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
        rcases hp1 with ⟨s, hc, hp⟩
        exact ⟨s, forallCallAt_congr hc (callTok_none_of_idle_or_ret hc.1 (by rcases hp with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))), hp⟩
      have hr0' := raw4Rest_congr hr0 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hr1' := raw4Rest_congr hr1 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact ⟨hde', hbe', hp0', hp1', hr0', hr1'⟩
    have lift2' {idx : ForallCallIdx}
        (hp : ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
        ∃ st, ForallCallAt emb caller ret idx st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
      rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    rcases hcb with ⟨rfl, hbits, ⟨st, u, hc, hph, htok⟩, hbd⟩ |
      ⟨⟨st, hc, hph⟩, hbd⟩ |
      ⟨hsndB, hbits, ⟨st, u, hc, hph, htok⟩, hspB⟩ |
      ⟨hsndB, ⟨st, hc, hph⟩, hbd⟩ |
      ⟨hsndB, hbits, ⟨st, u, hc, hph, htok⟩, hbd⟩
    · -- cb PreP1
      have hcs := (callCalleeStat_of_live hc.1).1 hph
      rcases callV_step_quiet (hc_call .cb) hc htok hcs (Or.inl hph) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hph', hc', huE, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x hcb _ _ => hfr x hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x hx.2.1
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inl ⟨rfl, hbits', ⟨st', u', hc', hp', htok'⟩, hbd'⟩⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hbd'⟩⟩⟩, hframe⟩))
      · rw [hph] at hbad; cases hbad
      · rcases hph' with ⟨_, hp1'⟩ | ⟨hbad, _⟩
        · have hme := modRun_enter hembB hbd hbits houterB huE hgrab hu' hoth
          have hk := keep_p01 (fun x hcb hbd' _ => hme.2 x (hcb (.logic .E)) hbd')
          have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
            fun x hx => hme.2 x (hx.2.1 (.logic .E)) hx.2.2.2.2.2.2.1
          rcases hme.1 with hp1_b | hd_b
          · exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
              Or.inr (Or.inl ⟨⟨_, hc', hp1'⟩, hp1_b⟩)⟩)⟩, hframe⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
              Or.inr (Or.inr (Or.inr (Or.inr hd_b)))⟩⟩, hframe⟩))
        · rw [hph] at hbad; cases hbad
      · rw [hph] at hbad; cases hbad
    · -- cb WaitP1
      rcases ih houterB hbd with
        hdead | ⟨⟨mode', hok, hbd'⟩, hfr⟩ | ⟨v0', _, v1', heq, hsndB, hspB, hbits', hu', hgrab, _, hoth, huOut⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x _ hbd' hb => hfr x hbd' hb)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2
        cases mode' with
        | p1 v0' v1' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨v1', hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hbd'⟩)⟩)⟩, hframe⟩)
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inr (Or.inl ⟨⟨v1', Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inr hbd')))⟩⟩, hframe⟩))
      · cases heq
        have hretC := callV_retP1 (hc_call .cb) hc (Or.inl hph) huOut hgrab hu' hoth
        have hk := keep_p01 (fun x hcb hbd' _ => hretC.2.2.2.2.2 x (hbd' (LowerModV.out body)) hcb)
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hretC.2.2.2.2.2 x (hx.2.2.2.2.2.2.1 (LowerModV.out body)) hx.2.1
        rcases hretC.2.2.2.1 hph with hlive | hdead
        · exact Or.inr (Or.inl ⟨⟨v1', hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inl ⟨hsndB, hbits', ⟨_, .o0, hretC.1, hlive, hretC.2.1⟩, hspB⟩))⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1', Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inl ⟨hbits', ⟨_, .o0, hretC.1, hdead, hretC.2.2.1, hretC.2.1⟩, hspB⟩))⟩⟩, hframe⟩))
      · cases hbad
    · -- cb PreP2
      have hcs := (callCalleeStat_of_live hc.1).2.1 hph
      rcases callV_step_returned (hc_call .cb) hc htok hcs (Or.inl hph) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨st2, hc2', hph2, huEnt, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x hcb _ _ => hfr x hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hspB' := modSplit_congr hspB (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x hx.2.1
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inl ⟨hsndB, hbits', ⟨st', u', hc', hp', htok'⟩, hspB'⟩))⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hspB'⟩))⟩⟩, hframe⟩))
      · have hk := keep_p01 (fun x hcb hbd' _ => hfr x (hbd' (LowerModV.ent body)) hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))

        have houter' : OuterPortsSafe Φ emb μ' :=
          outerPortsSafe_congr houter (fun m hm => hfr _
            (fun h => hm (.inr (.inr (.inr (LowerModV.ent body)))) (Sum.inl.inj (Sum.inr.inj h)))
            (fun u h => hm (.inr (.inl (.cb, u))) (Sum.inl.inj (Sum.inr.inj h))))
        have hc2_k : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
          rcases hc2 with ⟨s, hc2a, hp2a⟩
          exact ⟨s, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 hp2a)
            (fun u => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2a⟩
        have hc4_k : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
          rcases hc4 with ⟨s, hc4a, hp4a⟩
          exact ⟨s, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 hp4a)
            (fun u => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4a⟩
        have hr2_k := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hr3_k := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have houterB'' := outerPortsSafe_forall_body hemb houter' (fun ridx => by
          cases ridx
          · exact ⟨lift2' hk.2.2.1, hk.2.2.2.2.1⟩
          · exact ⟨lift2' hk.2.2.2.1, hk.2.2.2.2.2⟩
          · exact ⟨hc2_k, hr2_k⟩
          · exact ⟨hc4_k, hr3_k⟩)
        have hbd' := modRun_p2_enter hspB hbits' houterB'' huEnt
          (fun x hx => hfr _ (fun h => hx (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x (hx.2.2.2.2.2.2.1 (LowerModV.ent body)) hx.2.1
        rcases hph2 with ⟨_, hlive | hdead⟩ | ⟨hbad, _⟩
        · exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hsndB, ⟨st2, hc2', hlive⟩, hbd'⟩)))⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hc2', hdead⟩, hbd'⟩)))⟩⟩, hframe⟩))
        · rw [hph] at hbad; cases hbad
    · -- cb WaitP2
      rcases ih houterB hbd with
        hdead | ⟨⟨mode', hok, hbd'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hbd', hbits', huO, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x _ hbd' hb => hfr x hbd' hb)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v' =>
          subst hok
          exact Or.inr (Or.inl ⟨⟨v', hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hsndB, ⟨st, hc', hph⟩, hbd'⟩)))⟩)⟩, hframe⟩)
        | dead v' =>
          exact Or.inr (Or.inr (Or.inl ⟨⟨v', Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inr hbd')))⟩⟩, hframe⟩))
      · cases hbad
      · cases heq
        dsimp only [ForallCallAt, forallCallPorts] at hc
        have ⟨hc', htok', _, hpost, _⟩ := callAt_retP2 hc (Or.inl hph) huO
          (fun u hu => hfr _ (fun h => hu (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hk := keep_p01 (fun x hcb hbd' _ => hfr x (hcb (.logic .O)) hbd')
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x (hx.2.1 (.logic .O)) hx.2.2.2.2.2.2.1
        exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨hsndB, hbits', ⟨_, .O, hc', hpost hph, htok'⟩, hbd'⟩)))⟩)⟩, hframe⟩)
    · -- cb PostP2 -> exits to be, making bi single.
      have hcs := (callCalleeStat_of_live hc.1).2.2 hph
      rcases callV_step_quiet (hc_call .cb) hc htok hcs (Or.inr (Or.inl hph)) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hbad, _⟩ | ⟨_, hret', hc', _, hu', hgrab, _, hoth⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x hcb _ _ => hfr x hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x hx.2.1
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        · exact Or.inr (Or.inl ⟨⟨v1, hk.1, Or.inr (Or.inl ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨hsndB, hbits', ⟨st', u', hc', hp', htok'⟩, hbd'⟩)))⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inl ⟨lift2' hk.2.2.1, lift2' hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
            Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hbd'⟩⟩⟩, hframe⟩))
      · rw [hph] at hbad; cases hbad
      · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hph] at h1; cases h1)
      · dsimp only [forallCallPorts] at hu' hgrab hoth
        rw [hbe] at hu' hoth
        have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
          have hb := callState_phase_basic hc'.1; rw [hret'] at hb
          have hA : μ'.val (.inr (.inl (emb (.inr (.inl (.cb, .logic .A)))))) = .inr (.inl (emb (.inl .di))) := by
            rw [hc'.2.1 .A, hb.2.2.2.2.1]; rfl
          rw [← hA, μ'.prop]
        have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
          rw [hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hde
        have hbits' := allBitsRest_congr hbits (fun v' b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
          rcases hp0 with ⟨s, hc0, hp0a⟩
          exact ⟨s, forallCallAt_congr hc0 (callTok_none_of_idle_or_ret hc0.1 (by rcases hp0a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hoth _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))), hp0a⟩
        have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) := by
          rcases hp1 with ⟨s, hc1, hp1a⟩
          exact ⟨s, forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hoth _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))), hp1a⟩
        have hr0' := raw4Rest_congr hr0 (fun r => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        have hr1' := raw4Rest_congr hr1 (fun r => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inr ⟨hsndB, hdi', hgrab, ⟨_, hc', hret'⟩, hbd',
          Or.inl ⟨hbits', hu', hp0', hp1', hr0', hr1'⟩⟩)⟩,
          fun x hx => hoth x (hx.2.1 (.logic .B)) (hx.1 .be) (hx.1 .bi)⟩)
  · -- After cb returned (AtBi, InP0, InP1)
    rcases hbi with ⟨hbits, hu, ⟨sp0, hcp0, hpp0⟩, ⟨sp1, hcp1, hpp1⟩, hr0, hr1⟩ |
      ⟨hrp0, ⟨sp1, hcp1, hpp1⟩, hr1⟩ |
      ⟨hrp1, ⟨sp0, hcp0, hpp0⟩, hr0⟩
    · -- AtBi -> branches to p0 or p1.
      rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
      rw [hemb.node_eq (.inl .bi)] at hw_out
      simp only [modHTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
      rcases hw_out with rfl | rfl
      · -- enters p0
        have hsafe0 := outerPortsSafe_forall_port hemb houter hbd .p0 (fun ridx' hne' => by
          cases ridx'
          · exact absurd rfl hne'
          · exact ⟨⟨sp1, hcp1, by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩, hr1⟩
          · exact ⟨hc2, hr2⟩
          · exact ⟨hc4, hr3⟩)
        have hdisj0 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p0, u))) ≠ emb (.inr (.inr (.inl (.p0, r)))) :=
          fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
        have hrc := rawCall_enter (hc_call .p0) hraw_all.1 hdisj0 hcp0 hpp0 hr0 hbits hsafe0 hu hws hu' hoth
        have hfr := hrc.2
        have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
        have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hdi
        have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
        have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpcb⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
          ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpp1⟩
        have hr1' := raw4Rest_congr hr1 (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x (hx.1 .bi) hx.2.2.1
        rcases hrc.1 with hp | hd
        · exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inr ⟨hsndB, hdi', hbe', hcb', hbd', Or.inr (Or.inl ⟨hp, hp1', hr1'⟩)⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inr ⟨⟨_, hcb'.choose_spec.1, Or.inr (Or.inr hcb'.choose_spec.2)⟩, hbd',
            Or.inl ⟨⟨_, hp1'.choose_spec.1, by rcases hp1'.choose_spec.2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩, hr1', hd⟩⟩⟩, hframe⟩))
      · -- enters p1
        have hsafe1 := outerPortsSafe_forall_port hemb houter hbd .p1 (fun ridx' hne' => by
          cases ridx'
          · exact ⟨⟨sp0, hcp0, by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩, hr0⟩
          · exact absurd rfl hne'
          · exact ⟨hc2, hr2⟩
          · exact ⟨hc4, hr3⟩)
        have hdisj1 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p1, u))) ≠ emb (.inr (.inr (.inl (.p1, r)))) :=
          fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
        have hrc := rawCall_enter (hc_call .p1) hraw_all.2.1 hdisj1 hcp1 hpp1 hr1 hbits hsafe1 hu hws hu' hoth
        have hfr := hrc.2
        have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
        have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hdi
        have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
          rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
        have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpcb⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
          ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpp0⟩
        have hr0' := raw4Rest_congr hr0 (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x (hx.1 .bi) hx.2.2.2.1
        rcases hrc.1 with hp | hd
        · exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inr ⟨hsndB, hdi', hbe', hcb', hbd', Or.inr (Or.inr ⟨hp, hp0', hr0'⟩)⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨v1, Or.inr ⟨⟨_, hcb'.choose_spec.1, Or.inr (Or.inr hcb'.choose_spec.2)⟩, hbd',
            Or.inr ⟨⟨_, hp0'.choose_spec.1, by rcases hp0'.choose_spec.2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩, hr0', hd⟩⟩⟩, hframe⟩))
    · -- InP0 (RawCallP1 on p0, ret = c1.O)
      have hdisj0 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p0, u))) ≠ emb (.inr (.inr (.inl (.p0, r)))) :=
        fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
      rcases rawCallP1_step (hc_call .p0) hraw_all.1 hdisj0
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) hrp0 hstep with
        hdead | ⟨hp0', hfr⟩ | ⟨v', hd', hfr⟩ | ⟨hspec, ⟨sp0', hcp0', hret0'⟩, hr0', hbits', hu', hgrab, _, hoth, huB⟩
      · exact Or.inl hdead
      · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hde
        have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hdi
        have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hbe
        have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hpcb⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
          ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hpp1⟩
        have hr1' := raw4Rest_congr hr1 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inr ⟨hsndB, hdi', hbe', hcb', hbd', Or.inr (Or.inl ⟨hp0', hp1', hr1'⟩)⟩)⟩,
          fun x hx => hfr x hx.2.2.1 hx.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩)
      · have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), Or.inr (Or.inr hpcb)⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
          ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))),
            by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
        have hr1' := raw4Rest_congr hr1 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr (Or.inr (Or.inl ⟨⟨v', Or.inr ⟨hcb', hbd', Or.inl ⟨hp1', hr1', hd'⟩⟩⟩,
          fun x hx => hfr x hx.2.2.1 hx.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩))
      · -- p0 finished and grabbed c1.O.
        have hv1 : v1 v = false := hspec.1
        have hupd : Function.update v1 v (portOutVal .r0) = v1 := by
          funext w; by_cases hw : w = v <;> simp [Function.update, portOutVal, hw, hv1]
        rw [hupd] at hbits'
        cases which with
        | true =>
          -- Mismatched branch: p0 grabbed c1.O while c1 is CallO0Safe -> CallO0Trapped -> BitDead.
          rcases hothO with ⟨s1', hc1', hp1'⟩
          have hsafe1 := callAt_o0Safe (hc_call .c1) hc1' hp1'
          have hO1 : μ.val (.inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) = .inr (.inl (emb (.inr (.inl (.c1, .logic .o0))))) := hsafe1.1
          rw [hO1] at hu' hoth
          have hne_c1 (u : CallV) (h1 : u ≠ .logic .O) (h2 : u ≠ .logic .o0) :
              μ'.val (.inr (.inl (emb (.inr (.inl (.c1, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.c1, u)))))) :=
            hoth _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
              (fun h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨_, _, _, _, _, hc_call .c1, hu',
            by rw [hne_c1 (.logic .x0) (by decide) (by decide)]; exact hsafe1.2.1,
            by rw [hne_c1 (.so .d) (by decide) (by decide)]; exact hsafe1.2.2.1,
            by rw [hne_c1 (.so .b) (by decide) (by decide)]; exact hsafe1.2.2.2⟩)))
        | false =>
          -- Expected branch: p0 grabbed c1.O; build ForallSubSplit false.

          have hmne_of_mate : ∀ (u : LowerModV (.forallVar v s0 s1 body)),
              u ≠ .inr (.inl (.p0, .logic .B)) → u ≠ .inr (.inl (.c1, .logic .O)) →
              μ.val (.inr (.inl (emb u))) ≠ .inr (.inl (emb (.inr (.inl (.c1, .logic .O))))) →
              μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
            fun u h1 h2 h3 => hoth _ (fun h => h1 (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun h => h2 (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun h => h3 (by rw [h, μ.prop]))
          have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (.c1, .logic .E))))) := by
            rw [hmne_of_mate (.inl .de) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hde]; exact fun h => CallLogicV.noConfusion (CallV.logic.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2))]; exact hde
          have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
            rw [hmne_of_mate (.inl .di) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hdi]; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)]; exact hdi
          have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
            rw [hmne_of_mate (.inl .be) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hbe]; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)]; exact hbe
          have hbi' : μ'.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (.p0, .logic .A))))) := by
            have hb := callState_phase_basic hcp0'.1; rw [hret0'] at hb
            have hA : μ'.val (.inr (.inl (emb (.inr (.inl (.p0, .logic .A)))))) = .inr (.inl (emb (.inl .bi))) := by
              rw [hcp0'.2.1 .A, hb.2.2.2.2.1]; rfl
            rw [← hA, μ'.prop]
          have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
            ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
              (fun u => hmne_of_mate (.inr (.inl (.cb, u)))
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (by rcases callAt_ret_closed (by unfold ForallCallAt at hccb; exact hccb) hpcb u with ⟨u', hu'⟩ | hu' | hu'
                    · rw [hu']; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1
                    · rw [hu']; exact fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))
                    · rw [hu']; exact fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))), hpcb⟩
          have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
            ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
              (fun u => hmne_of_mate (.inr (.inl (.p1, u)))
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (by rcases callAt_idle_closed (by unfold ForallCallAt at hcp1; exact hcp1) hpp1 u with ⟨u', _, hu'⟩
                    rw [hu']; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpp1⟩
          have hr1' : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ' := by
            have hneR (r : Raw4V) (h3 : μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) ≠ .inr (.inl (emb (.inr (.inl (.c1, .logic .O)))))) :
                μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p1, r))))))) :=
              hmne_of_mate (.inr (.inr (.inl (.p1, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)) h3
            exact ⟨by rw [hneR .ent (by rw [hr1.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr1.1,
              by rw [hneR .c (by rw [hr1.2.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr1.2.1,
              by rw [hneR (.sr .d) (by rw [hr1.2.2.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr1.2.2.1,
              by rw [hneR (.sr .b) (by rw [hr1.2.2.2]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr1.2.2.2⟩
          have hbd' := modIdle_congr hbd (fun x => hmne_of_mate (.inr (.inr (.inr x)))
            (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h))
            (by rcases modIdle_closed hembB hbd x with ⟨x', _, hx'⟩
                rw [hx']; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          exact Or.inr (Or.inr (Or.inr ⟨hsndB, hv1,
            ⟨hde', hdi', hbe', hbi', hcb', ⟨sp0', hcp0', hret0'⟩, hp1', hr0', hr1', hbd'⟩,
            hbits', hu', hgrab, huB, hoth⟩))
    · -- InP1 (RawCallP1 on p1, ret = c3.O)
      have hdisj1 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p1, u))) ≠ emb (.inr (.inr (.inl (.p1, r)))) :=
        fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
      rcases rawCallP1_step (hc_call .p1) hraw_all.2.1 hdisj1
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) hrp1 hstep with
        hdead | ⟨hp1', hfr⟩ | ⟨v', hd', hfr⟩ | ⟨hspec, ⟨sp1', hcp1', hret1'⟩, hr1', hbits', hu', hgrab, _, hoth, huB⟩
      · exact Or.inl hdead
      · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .E))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hde
        have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hdi
        have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))]; exact hbe
        have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hpcb⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
          ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hpp0⟩
        have hr0' := raw4Rest_congr hr0 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr (Or.inl ⟨⟨v1, hde', Or.inr (Or.inr ⟨hsndB, hdi', hbe', hcb', hbd', Or.inr (Or.inr ⟨hp1', hp0', hr0'⟩)⟩)⟩,
          fun x hx => hfr x hx.2.2.2.1 hx.2.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩)
      · have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
          ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), Or.inr (Or.inr hpcb)⟩
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
          ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
            (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))),
            by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
        have hr0' := raw4Rest_congr hr0 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr (Or.inr (Or.inl ⟨⟨v', Or.inr ⟨hcb', hbd', Or.inr ⟨hp0', hr0', hd'⟩⟩⟩,
          fun x hx => hfr x hx.2.2.2.1 hx.2.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩))
      · -- p1 finished and grabbed c3.O.
        have hv1 : v1 v = true := hspec.1
        have hupd : Function.update v1 v (portOutVal .r1) = v1 := by
          funext w; by_cases hw : w = v <;> simp [Function.update, portOutVal, hw, hv1]
        rw [hupd] at hbits'
        cases which with
        | false =>
          -- Mismatched branch: p1 grabbed c3.O while c3 is CallO0Safe -> CallO0Trapped -> BitDead.
          rcases hothO with ⟨s3', hc3', hp3'⟩
          have hsafe3 := callAt_o0Safe (hc_call .c3) hc3' hp3'
          have hO3 : μ.val (.inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) = .inr (.inl (emb (.inr (.inl (.c3, .logic .o0))))) := hsafe3.1
          rw [hO3] at hu' hoth
          have hne_c3 (u : CallV) (h1 : u ≠ .logic .O) (h2 : u ≠ .logic .o0) :
              μ'.val (.inr (.inl (emb (.inr (.inl (.c3, u)))))) = μ.val (.inr (.inl (emb (.inr (.inl (.c3, u)))))) :=
            hoth _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
              (fun h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
              (fun h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨_, _, _, _, _, hc_call .c3, hu',
            by rw [hne_c3 (.logic .x0) (by decide) (by decide)]; exact hsafe3.2.1,
            by rw [hne_c3 (.so .d) (by decide) (by decide)]; exact hsafe3.2.2.1,
            by rw [hne_c3 (.so .b) (by decide) (by decide)]; exact hsafe3.2.2.2⟩)))
        | true =>
          -- Expected branch: p1 grabbed c3.O; build ForallSubSplit true.
          have hmne_of_mate : ∀ (u : LowerModV (.forallVar v s0 s1 body)),
              u ≠ .inr (.inl (.p1, .logic .B)) → u ≠ .inr (.inl (.c3, .logic .O)) →
              μ.val (.inr (.inl (emb u))) ≠ .inr (.inl (emb (.inr (.inl (.c3, .logic .O))))) →
              μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
            fun u h1 h2 h3 => hoth _ (fun h => h1 (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun h => h2 (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
              (fun h => h3 (by rw [h, μ.prop]))
          have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inr (.inl (.c3, .logic .E))))) := by
            rw [hmne_of_mate (.inl .de) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hde]; exact fun h => CallLogicV.noConfusion (CallV.logic.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2))]; exact hde
          have hdi' : μ'.val (.inr (.inl (emb (.inl .di)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .A))))) := by
            rw [hmne_of_mate (.inl .di) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hdi]; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)]; exact hdi
          have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
            rw [hmne_of_mate (.inl .be) (fun h => Sum.noConfusion h) (fun h => Sum.noConfusion h)
              (by rw [hbe]; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)]; exact hbe
          have hbi' : μ'.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (.p1, .logic .A))))) := by
            have hb := callState_phase_basic hcp1'.1; rw [hret1'] at hb
            have hA : μ'.val (.inr (.inl (emb (.inr (.inl (.p1, .logic .A)))))) = .inr (.inl (emb (.inl .bi))) := by
              rw [hcp1'.2.1 .A, hb.2.2.2.2.1]; rfl
            rw [← hA, μ'.prop]
          have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ callPhase st = .liveReturned :=
            ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (Or.inr (Or.inr hpcb)))
              (fun u => hmne_of_mate (.inr (.inl (.cb, u)))
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (by rcases callAt_ret_closed (by unfold ForallCallAt at hccb; exact hccb) hpcb u with ⟨u', hu'⟩ | hu' | hu'
                    · rw [hu']; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1
                    · rw [hu']; exact fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))
                    · rw [hu']; exact fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))), hpcb⟩
          have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
            ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
              (fun u => hmne_of_mate (.inr (.inl (.p0, u)))
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
                (by rcases callAt_idle_closed (by unfold ForallCallAt at hcp0; exact hcp0) hpp0 u with ⟨u', _, hu'⟩
                    rw [hu']; exact fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hpp0⟩
          have hr0' : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ' := by
            have hneR (r : Raw4V) (h3 : μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) ≠ .inr (.inl (emb (.inr (.inl (.c3, .logic .O)))))) :
                μ'.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) = μ.val (.inr (.inl (emb (.inr (.inr (.inl (.p0, r))))))) :=
              hmne_of_mate (.inr (.inr (.inl (.p0, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)) h3
            exact ⟨by rw [hneR .ent (by rw [hr0.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr0.1,
              by rw [hneR .c (by rw [hr0.2.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr0.2.1,
              by rw [hneR (.sr .d) (by rw [hr0.2.2.1]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr0.2.2.1,
              by rw [hneR (.sr .b) (by rw [hr0.2.2.2]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))]; exact hr0.2.2.2⟩
          have hbd' := modIdle_congr hbd (fun x => hmne_of_mate (.inr (.inr (.inr x)))
            (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h))
            (by rcases modIdle_closed hembB hbd x with ⟨x', _, hx'⟩
                rw [hx']; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          exact Or.inr (Or.inr (Or.inr ⟨hsndB, hv1,
            ⟨hde', hdi', hbe', hbi', hcb', hp0', ⟨sp1', hcp1', hret1'⟩, hr0', hr1', hbd'⟩,
            hbits', hu', hgrab, huB, hoth⟩))

/-- Step `ForallSubP2` by one `HTStep`. -/
theorem forallSubP2_step {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {v1 : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hc2 : ∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hc4 : ∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hr2 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ)
    (hr3 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ)
    (h : ForallSubP2 emb caller ret which v1 μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (ForallSubP2 emb caller ret which v1 μ' ∧
      ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    (ForallSubDead emb caller ret v1 μ' ∧
      ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    (ForallSubIdle emb caller ret μ' ∧ AllBitsRest Φ v1 μ' ∧
      HTUniqueAt μ' (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O)))))) ∧
      ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O))))) →
        OutsideForallSub emb x → μ'.val x = μ.val x) := by
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  rcases h with ⟨hbd, ⟨so, hco, hpo⟩, hro, hbody2⟩
  have hpo3 : callPhase so = .idleClean ∨ callPhase so = .idleDirty ∨ callPhase so = .liveReturned := by
    rcases hpo with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
  have hneq_o_cb : (if which then ForallCallIdx.p0 else ForallCallIdx.p1) ≠ .cb := by cases which <;> decide
  have hneq_p_cb : (if which then ForallCallIdx.p1 else ForallCallIdx.p0) ≠ .cb := by cases which <;> decide
  have hneq_o_p : (if which then ForallCallIdx.p0 else ForallCallIdx.p1) ≠ (if which then .p1 else .p0) := by cases which <;> decide
  have hneq_c_sub : (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .cb ∧
      (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p0 ∧
      (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p1 := by cases which <;> decide

  rcases hbody2 with ⟨hbits, hu, hdi, hbe, hbi, ⟨scb, hccb, hpcb⟩, ⟨sp, hcp, hpp⟩, hrp⟩ |
    ⟨hbits, hde, hbe, hbi, ⟨scb, u, hccb, hpcb, htok⟩, ⟨sp, hcp, hpp⟩, hrp⟩ |
    ⟨hbits, hde, hu, hbi, ⟨scb, hccb, hpcb⟩, ⟨sp, hcp, hpp⟩, hrp⟩ |
    ⟨hde, hbe, ⟨scb, hccb, hpcb⟩, hrp2⟩
  · -- 1. AtDe: de grabs di, cb.A becomes single -> cb liveUnwind
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq (.inl .de)] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.nil_append, List.mem_singleton] at hw_out
    subst hw_out
    rw [hdi] at hu' hoth
    have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by rw [← hws, μ'.prop]
    have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
      rw [hoth _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
    have hbi' : μ'.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) := by
      rw [hoth _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbi
    dsimp only [ForallCallAt, forallCallPorts] at hccb
    have ⟨hccb', htok', _, hpcb'⟩ := callAt_unwind hccb hpcb hu' (fun u huA => hoth _
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2))
    have hbd' := modIdle_congr hbd (fun x => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hoth _
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => hneq_o_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
    have hcp' := forallCallAt_congr hcp (callTok_none_of_idle_or_ret hcp.1 (Or.inr (Or.inr hpp))) (fun u => hoth _
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => hneq_p_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
    have hro' := raw4Rest_congr hro (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hrp' := raw4Rest_congr hrp (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hbits' := allBitsRest_congr hbits (fun v' b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
      (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
    exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro',
      Or.inr (Or.inl ⟨hbits', hde', hbe', hbi', ⟨_, .A, hccb', hpcb', htok'⟩, ⟨sp, hcp', hpp⟩, hrp'⟩)⟩,
      fun x hx => hoth x (hx.1 .de) (hx.1 .di) (hx.2.1 (.logic .A))⟩)
  · -- 2. cb liveUnwind
    have hcs := (callState_phase_basic hccb.1)
    rw [hpcb] at hcs
    rcases callV_step_quiet (hc_call .cb) hccb htok hcs.2.1 (Or.inr (Or.inr (Or.inl hpcb))) hstep with
      hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨_, ⟨st', hc', hph'⟩, hu_be, hfr⟩ |
      ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact Or.inl hdead
    · have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hfr _
        (fun _ h => hneq_o_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hcp' := forallCallAt_congr hcp (callTok_none_of_idle_or_ret hcp.1 (Or.inr (Or.inr hpp))) (fun u => hfr _
        (fun _ h => hneq_p_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hro' := raw4Rest_congr hro (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hrp' := raw4Rest_congr hrp (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx => hfr x hx.2.1
      rw [hpcb] at hok
      cases hph2 : callPhase st' <;> rw [hph2] at hok <;> try cases hok
      · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
        have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inr (.inl (.cb, .logic .B))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
        have hbi' : μ'.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) := by
          rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbi
        exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro',
          Or.inr (Or.inl ⟨hbits', hde', hbe', hbi', ⟨st', u', hc', hph2, htok'⟩, ⟨sp, hcp', hpp⟩, hrp'⟩)⟩, hframe⟩)
      · cases which
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨⟨sp, hcp', Or.inr (Or.inr hpp)⟩, ⟨so, hco', hpo3⟩, hrp', hro',
            Or.inl ⟨hbits', ⟨st', u', hc', hph2, hcs', htok'⟩, hbd'⟩⟩, hframe⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨⟨so, hco', hpo3⟩, ⟨sp, hcp', Or.inr (Or.inr hpp)⟩, hro', hrp',
            Or.inl ⟨hbits', ⟨st', u', hc', hph2, hcs', htok'⟩, hbd'⟩⟩, hframe⟩))
    · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
        rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
      have hbi' : μ'.val (.inr (.inl (emb (.inl .bi)))) = .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .A))))) := by
        rw [hfr _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbi
      have hbd' := modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hfr _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ h => hneq_o_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hcp' := forallCallAt_congr hcp (callTok_none_of_idle_or_ret hcp.1 (Or.inr (Or.inr hpp))) (fun u => hfr _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ h => hneq_p_cb (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hro' := raw4Rest_congr hro (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hrp' := raw4Rest_congr hrp (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro',
        Or.inr (Or.inr (Or.inl ⟨hbits', hde', hu_be, hbi', ⟨st', hc', hph'⟩, ⟨sp, hcp', hpp⟩, hrp'⟩))⟩,
        fun x hx => hfr x (hx.1 .be) hx.2.1⟩)
    · rw [hpcb] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rw [hpcb] at hbad; cases hbad
  · -- 3. AtBe: be grabs bi, pIdx.A becomes single -> RawCallP2 on pIdx
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [hemb.node_eq (.inl .be)] at hw_out
    simp only [modHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    rw [hbi] at hu' hoth
    have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by rw [← hws, μ'.prop]
    have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
      rw [hoth _ (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => ForallCtrlV.noConfusion (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
    have hbd' := modIdle_congr hbd (fun x => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hcb3 : callPhase scb = .idleClean ∨ callPhase scb = .idleDirty ∨ callPhase scb = .liveReturned := by
      rcases hpcb with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hcb3) (fun u => hoth _
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => hneq_p_cb.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
    have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hoth _
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => hneq_o_p (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
    have hro' := raw4Rest_congr hro (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hrp' := raw4Rest_congr hrp (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hbits' := allBitsRest_congr hbits (fun v' b => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj h))
      (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h)))
    have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hoth _
      (fun h => hm (.inl .be) (Sum.inl.inj (Sum.inr.inj h)))
      (fun h => hm (.inl .bi) (Sum.inl.inj (Sum.inr.inj h)))
      (fun h => hm (.inr (.inl (if which then .p1 else .p0, .logic .A))) (Sum.inl.inj (Sum.inr.inj h))))
    have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
      rcases hc2 with ⟨s, hc2a, hp2a⟩
      exact ⟨s, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 hp2a) (fun u => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => by have h1 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1; cases which <;> cases h1)), hp2a⟩
    have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
      rcases hc4 with ⟨s, hc4a, hp4a⟩
      exact ⟨s, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 hp4a) (fun u => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => by have h1 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1; cases which <;> cases h1)), hp4a⟩
    have hr2' := raw4Rest_congr hr2 (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hr3' := raw4Rest_congr hr3 (fun r => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
      (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
    have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx =>
      hoth x (hx.1 .be) (hx.1 .bi) (by cases which; exact hx.2.2.1 (.logic .A); exact hx.2.2.2.1 (.logic .A))
    cases which
    · have hsafe' := outerPortsSafe_forall_port hemb houter' hbd' .p0 (fun ridx' hne' => by
        cases ridx'
        · exact absurd rfl hne'
        · exact ⟨⟨so, hco', hpo3⟩, hro'⟩
        · exact ⟨hc2', hr2'⟩
        · exact ⟨hc4', hr3'⟩)
      dsimp only [ForallCallAt, forallCallPorts] at hcp
      have ⟨hcp1, htok1, _, hph1⟩ := callAt_unwind hcp hpp hu' (fun u huA => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2))
      exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro',
        Or.inr (Or.inr (Or.inr ⟨hde', hbe', ⟨scb, hccb', hpcb⟩, ⟨hsafe', _, hcp1, hph1, ⟨.A, htok1⟩, hrp', hbits'⟩⟩))⟩, hframe⟩)
    · have hsafe' := outerPortsSafe_forall_port hemb houter' hbd' .p1 (fun ridx' hne' => by
        cases ridx'
        · exact ⟨⟨so, hco', hpo3⟩, hro'⟩
        · exact absurd rfl hne'
        · exact ⟨hc2', hr2'⟩
        · exact ⟨hc4', hr3'⟩)
      dsimp only [ForallCallAt, forallCallPorts] at hcp
      have ⟨hcp1, htok1, _, hph1⟩ := callAt_unwind hcp hpp hu' (fun u huA => hoth _
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2))
      exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro',
        Or.inr (Or.inr (Or.inr ⟨hde', hbe', ⟨scb, hccb', hpcb⟩, ⟨hsafe', _, hcp1, hph1, ⟨.A, htok1⟩, hrp', hbits'⟩⟩))⟩, hframe⟩)
  · -- 4. RawCallP2 on pIdx -> exits to cIdx.O with ForallSubIdle.
    have hcb3 : callPhase scb = .idleClean ∨ callPhase scb = .idleDirty ∨ callPhase scb = .liveReturned := by
      rcases hpcb with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hdisj : ∀ (u : CallV) (r : Raw4V),
        emb (.inr (.inl (if which then .p1 else .p0, u))) ≠ emb (.inr (.inr (.inl (if which then .p1 else .p0, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    have hc_p : CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, u))))))
        (.inr (.inl (emb (.inl .bi))))
        (.inr (.inl (emb (.inr (.inr (.inl (if which then .p1 else .p0, .ent)))))))
        (.inr (.inl (emb (.inr (.inr (.inl (if which then .p1 else .p0, .out)))))))
        (.inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O)))))) := by
      cases which; exact hc_call .p0; exact hc_call .p1
    rcases rawCallP2_step hc_p hdisj hrp2 hstep with
      hdead | ⟨hrp2', hfr⟩ | ⟨hd', hfr⟩ | ⟨⟨sp', hcp', hpp'⟩, hu_cO, hrp', hbits', hfr⟩
    · exact Or.inl hdead
    · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
        rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
      have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by
        rw [hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
      have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hcb3) (fun u => hfr _
        (fun _ h => hneq_p_cb.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hfr _
        (fun _ h => hneq_o_p (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hro' := raw4Rest_congr hro (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      exact Or.inr (Or.inl ⟨⟨hbd', ⟨so, hco', hpo⟩, hro', Or.inr (Or.inr (Or.inr ⟨hde', hbe', ⟨scb, hccb', hpcb⟩, hrp2'⟩))⟩,
        fun x hx => hfr x (by cases which; exact hx.2.2.1; exact hx.2.2.2.1)⟩)
    · have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hcb3) (fun u => hfr _
        (fun _ h => hneq_p_cb.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hfr _
        (fun _ h => hneq_o_p (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hro' := raw4Rest_congr hro (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x := fun x hx =>
        hfr x (by cases which; exact hx.2.2.1; exact hx.2.2.2.1)
      cases which
      · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨⟨scb, hccb', hcb3⟩, hbd', Or.inl ⟨⟨so, hco', hpo3⟩, hro', hd'⟩⟩, hframe⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨⟨scb, hccb', hcb3⟩, hbd', Or.inr ⟨⟨so, hco', hpo3⟩, hro', hd'⟩⟩, hframe⟩))
    · have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
        rw [hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hde
      have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by
        rw [hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))]; exact hbe
      have hbd' := modIdle_congr hbd (fun x => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hcb3) (fun u => hfr _
        (fun h => hneq_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
        (fun _ h => hneq_p_cb.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hco' := forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo3) (fun u => hfr _
        (fun h => by have h1 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1; cases which <;> cases h1)
        (fun _ h => hneq_o_p (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      have hro' := raw4Rest_congr hro (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hframe : ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, .logic .O))))) →
          OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx =>
        hfr x hxc (by cases which; exact hx.2.2.1; exact hx.2.2.2.1)
      cases which
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hde', hbe', ⟨scb, hccb', hpcb⟩, ⟨sp', hcp', hpp'⟩, ⟨so, hco', hpo⟩, hrp', hro', hbd'⟩,
          hbits', hu_cO, hframe⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hde', hbe', ⟨scb, hccb', hpcb⟩, ⟨so, hco', hpo⟩, ⟨sp', hcp', hpp'⟩, hro', hrp', hbd'⟩,
          hbits', hu_cO, hframe⟩))

/-- Step `ForallSubDead` by one `HTStep`. -/
theorem forallSubDead_step {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hc2 : ∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hc4 : ∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hr2 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ)
    (hr3 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ)
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ForallSubDead emb caller ret val μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    ((∃ v1', ForallSubDead emb caller ret v1' μ') ∧
      ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x) := by
  have hembB := modEmbedded_forall_body hemb
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have hraw_all := modEmbedded_forall_raw hemb
  rcases h with ⟨hp0, hp1, hr0, hr1, hcb⟩ | ⟨⟨scb, hccb, hpcb⟩, hbd, hp⟩
  · -- Dead in cb / body
    have houterB : OuterPortsSafe Φ (M := body) (fun x => emb (.inr (.inr (.inr x)))) μ :=
      outerPortsSafe_forall_body hemb houter (fun ridx => by
        cases ridx
        · exact ⟨hp0, hr0⟩
        · exact ⟨hp1, hr1⟩
        · exact ⟨hc2, hr2⟩
        · exact ⟨hc4, hr3⟩)
    have keep_p01 (hfr : ∀ x,
        (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (.cb, u)))))) →
        (∀ y : LowerModV body, x ≠ .inr (.inl (emb (.inr (.inr (.inr y)))))) →
        (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x) :
        (∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
        (∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p0, r))))) μ' ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p1, r))))) μ' := by
      rcases hp0 with ⟨s0', hc0, hp0a⟩; rcases hp1 with ⟨s1', hc1, hp1a⟩
      refine ⟨⟨s0', forallCallAt_congr hc0 (callTok_none_of_idle_or_ret hc0.1 hp0a) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))), hp0a⟩,
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 hp1a) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))), hp1a⟩,
        raw4Rest_congr hr0 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h))),
        raw4Rest_congr hr1 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))⟩
    rcases hcb with ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hbd⟩ |
      ⟨⟨st, hc, hph⟩, v0', hbd⟩ |
      ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hspB⟩ |
      ⟨⟨st, hc, hph⟩, hbd⟩ | hbd
    · -- cb deadInside quiet + ModIdle body
      rcases callV_step_quiet (hc_call .cb) hc htok hcs (Or.inr (Or.inr (Or.inr hph))) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hph', hc', huE, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x hcb _ _ => hfr x hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hbd'⟩⟩⟩,
          fun x hx => hfr x hx.2.1⟩
      · rw [hph] at hbad; cases hbad
      · rcases hph' with ⟨hbad, _⟩ | ⟨_, hdw1⟩
        · rw [hph] at hbad; cases hbad
        · have hme := modRun_enter hembB hbd hbits houterB huE hgrab hu' hoth
          have hk := keep_p01 (fun x hcb hbd' _ => hme.2 x (hcb (.logic .E)) hbd')
          have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
            fun x hx => hme.2 x (hx.2.1 (.logic .E)) hx.2.2.2.2.2.2.1
          rcases hme.1 with hp1' | hd'
          · exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inl ⟨⟨_, hc', hdw1⟩, val, hp1'⟩)⟩⟩, hframe⟩
          · exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩⟩, hframe⟩
      · rw [hph] at hbad; cases hbad
    · -- cb deadWaitP1 + ModRun body (.p1 v0' val)
      rcases ih houterB hbd with
        hdead | ⟨⟨mode', hok, hbd'⟩, hfr⟩ | ⟨_, _, v1', heq, _, hspB, hbits', hu', hgrab, _, hoth, huOut⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x _ hbd' hb => hfr x hbd' hb)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2
        cases mode' with
        | p1 v0'' v1'' =>
          exact Or.inr ⟨⟨v1'', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inl ⟨⟨st, hc', hph⟩, v0'', hbd'⟩)⟩⟩, hframe⟩
        | p2 _ => exact False.elim hok
        | dead v1'' =>
          exact Or.inr ⟨⟨v1'', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr hbd')))⟩⟩, hframe⟩
      · cases heq
        have hretC := callV_retP1 (hc_call .cb) hc (Or.inr hph) huOut hgrab hu' hoth
        have hk := keep_p01 (fun x hcb hbd' _ => hretC.2.2.2.2.2 x (hbd' (LowerModV.out body)) hcb)
        exact Or.inr ⟨⟨v1', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inl ⟨hbits',
          ⟨_, .o0, hretC.1, hretC.2.2.2.2.1 hph, hretC.2.2.1, hretC.2.1⟩, hspB⟩))⟩⟩,
          fun x hx => hretC.2.2.2.2.2 x (hx.2.2.2.2.2.2.1 (LowerModV.out body)) hx.2.1⟩
      · cases hbad
    · -- cb deadInside returned + ModSplit body
      rcases callV_step_returned (hc_call .cb) hc htok hcs (Or.inr hph) hstep with
        hdead | ⟨st', u', hc', htok', hcs', hok, hfr⟩ | ⟨st2, hc2', hph2, huEnt, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x hcb _ _ => hfr x hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hspB' := modSplit_congr hspB (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hc', hp', hcs', htok'⟩, hspB'⟩))⟩⟩,
          fun x hx => hfr x hx.2.1⟩
      · have hk := keep_p01 (fun x hcb hbd' _ => hfr x (hbd' (LowerModV.ent body)) hcb)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hfr _
          (fun h => hm (.inr (.inr (.inr (LowerModV.ent body)))) (Sum.inl.inj (Sum.inr.inj h)))
          (fun u h => hm (.inr (.inl (.cb, u))) (Sum.inl.inj (Sum.inr.inj h))))
        have hc2_k : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
          rcases hc2 with ⟨s, hc2a, hp2a⟩
          exact ⟨s, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 hp2a) (fun u => hfr _
            (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2a⟩
        have hc4_k : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
          rcases hc4 with ⟨s, hc4a, hp4a⟩
          exact ⟨s, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 hp4a) (fun u => hfr _
            (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4a⟩
        have hr2_k := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hr3_k := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have houterB' := outerPortsSafe_forall_body hemb houter' (fun ridx => by
          cases ridx
          · exact ⟨hk.1, hk.2.2.1⟩
          · exact ⟨hk.2.1, hk.2.2.2⟩
          · exact ⟨hc2_k, hr2_k⟩
          · exact ⟨hc4_k, hr3_k⟩)
        have hbd' := modRun_p2_enter hspB hbits' houterB' huEnt
          (fun x hx => hfr _ (fun h => hx (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        rcases hph2 with ⟨hbad, _⟩ | ⟨_, hdw2⟩
        · rw [hph] at hbad; cases hbad
        · exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hc2', hdw2⟩, hbd'⟩)))⟩⟩,
            fun x hx => hfr x (hx.2.2.2.2.2.2.1 (LowerModV.ent body)) hx.2.1⟩
    · -- cb deadWaitP2 + ModRun body (.p2 val)
      rcases ih houterB hbd with
        hdead | ⟨⟨mode', hok, hbd'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨v', heq, hbd', hbits', huO, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x _ hbd' hb => hfr x hbd' hb)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hframe : ∀ x, OutsideForallSub emb x → μ'.val x = μ.val x :=
          fun x hx => hfr x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 v'' =>
          exact Or.inr ⟨⟨v'', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hbd'⟩)))⟩⟩, hframe⟩
        | dead v'' =>
          exact Or.inr ⟨⟨v'', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr hbd')))⟩⟩, hframe⟩
      · cases hbad
      · cases heq
        dsimp only [ForallCallAt, forallCallPorts] at hc
        have ⟨hc', htok', hcs', _, hdi⟩ := callAt_retP2 hc (Or.inr hph) huO
          (fun u hu => hfr _ (fun h => hu (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hk := keep_p01 (fun x hcb hbd' _ => hfr x (hcb (.logic .O)) hbd')
        exact Or.inr ⟨⟨val, Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inl ⟨hbits', ⟨_, .O, hc', hdi hph, hcs', htok'⟩, hbd'⟩⟩⟩,
          fun x hx => hfr x (hx.2.1 (.logic .O)) hx.2.2.2.2.2.2.1⟩
    · -- ModRun body (.dead val)
      rcases ih houterB hbd with
        hdead | ⟨⟨mode', hok, hbd'⟩, hfr⟩ | ⟨_, _, _, hbad, _⟩ | ⟨_, hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_p01 (fun x _ hbd' hb => hfr x hbd' hb)
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 _ => exact False.elim hok
        | dead v'' =>
          exact Or.inr ⟨⟨v'', Or.inl ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr hbd')))⟩⟩,
            fun x hx => hfr x hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2⟩
      · cases hbad
      · cases hbad
  · -- Dead in p0 or p1
    rcases hp with ⟨⟨sp1, hcp1, hpp1⟩, hr1, hd0⟩ | ⟨⟨sp0, hcp0, hpp0⟩, hr0, hd1⟩
    · have hdisj0 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p0, u))) ≠ emb (.inr (.inr (.inl (.p0, r)))) :=
        fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
      rcases rawCallDead_step (hc_call .p0) hraw_all.1 hdisj0 hd0 hstep with hdead | ⟨v', hd0', hfr⟩
      · exact Or.inl hdead
      · have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hpcb) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hcp1' := forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 hpp1) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hr1' := raw4Rest_congr hr1 (fun r => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr ⟨⟨v', Or.inr ⟨⟨scb, hccb', hpcb⟩, hbd', Or.inl ⟨⟨sp1, hcp1', hpp1⟩, hr1', hd0'⟩⟩⟩,
          fun x hx => hfr x hx.2.2.1 hx.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩
    · have hdisj1 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.p1, u))) ≠ emb (.inr (.inr (.inl (.p1, r)))) :=
        fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
      rcases rawCallDead_step (hc_call .p1) hraw_all.2.1 hdisj1 hd1 hstep with hdead | ⟨v', hd1', hfr⟩
      · exact Or.inl hdead
      · have hccb' := forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 hpcb) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hbd' := modIdle_congr hbd (fun x => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hcp0' := forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 hpp0) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hr0' := raw4Rest_congr hr0 (fun r => hfr _
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        exact Or.inr ⟨⟨v', Or.inr ⟨⟨scb, hccb', hpcb⟩, hbd', Or.inr ⟨⟨sp0, hcp0', hpp0⟩, hr0', hd1'⟩⟩⟩,
          fun x hx => hfr x hx.2.2.2.1 hx.2.2.2.2.2.1 (hx.2.2.2.2.2.2.2 v)⟩

/-- Transparent abbreviation for the 5-state `c1`/`c3` + `ForallSub` Phase-1 loop. -/
abbrev ForallCallSubP1 {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (which : Bool)
    (vStart val : Fin Φ.qprefix.length → Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
  (val = vStart ∧ AllBitsRest Φ val μ ∧
    (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .livePreP1 ∧ callTok st = some (.logic u)) ∧
    ForallSubIdle emb caller ret μ) ∨
  ((∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .liveWaitP1) ∧
    ForallSubP1 emb caller ret which vStart val μ) ∨
  (LowerModSound body vStart val ∧ val v = which ∧ AllBitsRest Φ val μ ∧
    (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .livePreP2 ∧ callTok st = some (.logic u)) ∧
    ForallSubSplit emb caller ret which μ) ∨
  (LowerModSound body vStart val ∧ val v = which ∧
    (∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .liveWaitP2) ∧
    ForallSubP2 emb caller ret which val μ) ∨
  (LowerModSound body vStart val ∧ val v = which ∧ AllBitsRest Φ val μ ∧
    (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .livePostP2 ∧ callTok st = some (.logic u)) ∧
    ForallSubIdle emb caller ret μ)

/-- Transparent abbreviation for the dead `c1`/`c3` + `ForallSub` body in `ModRun (.forallVar ...)`. -/
abbrev ForallCallSubDead {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    (emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ) (which : Bool)
    (val : Fin Φ.qprefix.length → Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
  (AllBitsRest Φ val μ ∧
    (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .quiet ∧ callTok st = some (.logic u)) ∧
    ForallSubIdle emb caller ret μ) ∨
  ((∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadWaitP1) ∧
    ∃ v0', ForallSubP1 emb caller ret which v0' val μ) ∨
  (AllBitsRest Φ val μ ∧
    (∃ st u, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadInside ∧ callCalleeStat st = .returned ∧ callTok st = some (.logic u)) ∧
    ForallSubSplit emb caller ret which μ) ∨
  ((∃ st, ForallCallAt emb caller ret cIdx st μ ∧ callPhase st = .deadWaitP2) ∧
    ForallSubP2 emb caller ret which val μ) ∨
  ForallSubDead emb caller ret val μ

/-- Step `ForallCallSubP1` (shared between Stage 1 `c1` and Stage 3 `c3` of `forallVar`). -/
theorem forallCallSub_p1_step {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {which : Bool} {vStart val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (hothO : ∃ st, ForallCallAt emb caller ret (if which then .c1 else .c3) st μ ∧
      (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hc2 : ∃ st, ForallCallAt emb caller ret .c2 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hc4 : ∃ st, ForallCallAt emb caller ret .c4 st μ ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned))
    (hr2 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ)
    (hr3 : Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ)
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ForallCallSubP1 emb caller ret which vStart val μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    let cIdx := if which then ForallCallIdx.c3 else ForallCallIdx.c1
    let nextA : LowerCoreV Φ := .inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))
    BitDead Φ μ' ∨
    ((∃ val', ForallCallSubP1 emb caller ret which vStart val' μ') ∧
      ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (cIdx, u)))))) → OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    ((∃ val', ForallCallSubDead emb caller ret which val' μ') ∧
      ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (cIdx, u)))))) → OutsideForallSub emb x → μ'.val x = μ.val x) ∨
    (LowerModSound body vStart val ∧ val v = which ∧ AllBitsRest Φ val μ' ∧
      (∃ st, ForallCallAt emb caller ret cIdx st μ' ∧ callPhase st = .liveReturned) ∧
      ForallSubIdle emb caller ret μ' ∧
      HTUniqueAt μ' (μ.val nextA) ∧
      μ'.val nextA = .inr (.inl (emb (.inr (.inl (cIdx, .logic .B))))) ∧
      HTUniqueAt μ (.inr (.inl (emb (.inr (.inl (cIdx, .logic .B)))))) ∧
      ∀ x, x ≠ .inr (.inl (emb (.inr (.inl (cIdx, .logic .B))))) → x ≠ nextA → x ≠ μ.val nextA → μ'.val x = μ.val x) := by
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have hne_c_sub : (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .cb ∧
      (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p0 ∧
      (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p1 := by cases which <;> decide
  have hc_c : CallEmbedded (lowerHT Φ)
      (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
      (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
      (.inr (.inl (emb (.inl .de))))
      (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
      (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) := by
    cases which; exact hc_call .c1; exact hc_call .c3
  rcases h with ⟨rfl, hbits, ⟨st, u, hc, hph, htok⟩, hsub⟩ |
    ⟨⟨st, hc, hph⟩, hsub⟩ |
    ⟨hsnd, hv, hbits, ⟨st, u, hc, hph, htok⟩, hsub⟩ |
    ⟨hsnd, hv, ⟨st, hc, hph⟩, hsub⟩ |
    ⟨hsnd, hv, hbits, ⟨st, u, hc, hph, htok⟩, hsub⟩
  · -- 1. cIdx livePreP1 + ForallSubIdle
    have hcs := (callCalleeStat_of_live hc.1).1 hph
    have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
        (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
        (.inr (.inl (emb (.inl .de))))
        (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
        (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
      cases which <;> exact hc
    rcases callV_step_quiet hc_c hc' htok hcs (Or.inl hph) hstep with
      hdead | ⟨st', u', hc1, htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
      ⟨hph', hc1, _, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
    · exact Or.inl hdead
    · have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun x => hfr _ (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st' μ' := by cases which <;> exact hc1
      rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
      · exact Or.inr (Or.inl ⟨⟨val, Or.inl ⟨rfl, hbits', ⟨st', u', hfc, hp', htok'⟩, hsub'⟩⟩, fun x hxc _ => hfr x hxc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inl ⟨hbits', ⟨st', u', hfc, hp', hcs', htok'⟩, hsub'⟩⟩, fun x hxc _ => hfr x hxc⟩))
    · rw [hph] at hbad; cases hbad
    · rcases hph' with ⟨_, hlw1⟩ | ⟨hbad, _⟩
      · have hse := forallSub_enter hemb hsub hbits hgrab hu' hoth
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callCallP1Hint st) μ' := by cases which <;> exact hc1
        exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inl ⟨⟨_, hfc, hlw1⟩, hse.1⟩)⟩,
          fun x hxc hx => hse.2 x (hxc (.logic .E)) (hx.1 .de) (hx.1 .di)⟩)
      · rw [hph] at hbad; cases hbad
    · rw [hph] at hbad; cases hbad
  · -- 2. cIdx liveWaitP1 + ForallSubP1
    rcases forallSubP1_step hemb houter hc2 hc4 hr2 hr3 hothO ih hsub hstep with
      hdead | ⟨⟨val', hsub'⟩, hfr⟩ | ⟨⟨val', hd'⟩, hfr⟩ |
      ⟨hsnd, hv, hsp', hbits', hu', hgrab, huB, hoth⟩
    · exact Or.inl hdead
    · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
      have hc' := forallCallAt_congr hc htok (fun u => hfr _ ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
        fun _ h => hne_c_sub.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => hne_c_sub.2.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => hne_c_sub.2.2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩)
      exact Or.inr (Or.inl ⟨⟨val', Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hsub'⟩)⟩, fun x _ hx => hfr x hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨val', Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩, fun x _ hx => hfr x hx⟩))
    · have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
          (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
          (.inr (.inl (emb (.inl .de))))
          (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
          (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
        cases which <;> exact hc
      have hretC := callV_retP1 hc_c hc' (Or.inl hph) huB hgrab hu' hoth
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callIntHint (callRetP1Hint st) .O) μ' := by cases which <;> exact hretC.1
      have hframe : ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
          OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx =>
        hretC.2.2.2.2.2 x (by cases which; exact hx.2.2.1 (.logic .B); exact hx.2.2.2.1 (.logic .B)) hxc
      rcases hretC.2.2.2.1 hph with hlive | hdead
      · exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inl ⟨hsnd, hv, hbits', ⟨_, .o0, hfc, hlive, hretC.2.1⟩, hsp'⟩))⟩, hframe⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inl ⟨hbits', ⟨_, .o0, hfc, hdead, hretC.2.2.1, hretC.2.1⟩, hsp'⟩))⟩, hframe⟩))
  · -- 3. cIdx livePreP2 + ForallSubSplit
    have hcs := (callCalleeStat_of_live hc.1).2.1 hph
    have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
        (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
        (.inr (.inl (emb (.inl .de))))
        (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
        (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
      cases which <;> exact hc
    rcases callV_step_returned hc_c hc' htok hcs (Or.inl hph) hstep with
      hdead | ⟨st', u', hc1, htok', hcs', hok, hfr⟩ | ⟨st2, hc2', hph2, huDe, hfr⟩
    · exact Or.inl hdead
    · have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubSplit_congr hsub (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun x => hfr _ (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st' μ' := by cases which <;> exact hc1
      rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
      · exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inl ⟨hsnd, hv, hbits', ⟨st', u', hfc, hp', htok'⟩, hsub'⟩))⟩, fun x hxc _ => hfr x hxc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hfc, hp', hcs', htok'⟩, hsub'⟩))⟩, fun x hxc _ => hfr x hxc⟩))
    · have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSub_p2_enter hsub hbits' huDe
        (fun c hc' => hfr _ (fun h => hc' (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st2 μ' := by cases which <;> exact hc2'
      have hframe : ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
          OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx => hfr x (hx.1 .de) hxc
      rcases hph2 with ⟨_, hlive | hdead⟩ | ⟨hbad, _⟩
      · exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd, hv, ⟨st2, hfc, hlive⟩, hsub'⟩)))⟩, hframe⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hfc, hdead⟩, hsub'⟩)))⟩, hframe⟩))
      · rw [hph] at hbad; cases hbad
  · -- 4. cIdx liveWaitP2 + ForallSubP2
    rcases forallSubP2_step hemb houter hc2 hc4 hr2 hr3 hsub hstep with
      hdead | ⟨hsub', hfr⟩ | ⟨hd', hfr⟩ | ⟨hsub', hbits', huO, hfr⟩
    · exact Or.inl hdead
    · have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
      have hc' := forallCallAt_congr hc htok (fun u => hfr _ ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
        fun _ h => hne_c_sub.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => hne_c_sub.2.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => hne_c_sub.2.2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
        fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩)
      exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd, hv, ⟨st, hc', hph⟩, hsub'⟩)))⟩, fun x _ hx => hfr x hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩, fun x _ hx => hfr x hx⟩))
    · have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
          (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
          (.inr (.inl (emb (.inl .de))))
          (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
          (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
        cases which <;> exact hc
      have ⟨hc1, htok1, _, hpost, _⟩ := callAt_retP2 hc' (Or.inl hph) huO (fun u hu => hfr _
        (fun h => hu (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
        ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
         fun _ h => hne_c_sub.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
         fun _ h => hne_c_sub.2.1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
         fun _ h => hne_c_sub.2.2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
         fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
         fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
         fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
         fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩)
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callRetP2Hint st) μ' := by cases which <;> exact hc1
      exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inr ⟨hsnd, hv, hbits', ⟨_, .O, hfc, hpost hph, htok1⟩, hsub'⟩)))⟩,
        fun x hxc hx => hfr x (hxc (.logic .O)) hx⟩)
  · -- 5. cIdx livePostP2 + ForallSubIdle -> exits cIdx.B grabbing nextA.
    have hcs := (callCalleeStat_of_live hc.1).2.2 hph
    have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
        (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
        (.inr (.inl (emb (.inl .de))))
        (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
        (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
      cases which <;> exact hc
    rcases callV_step_quiet hc_c hc' htok hcs (Or.inr (Or.inl hph)) hstep with
      hdead | ⟨st', u', hc1, htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ |
      ⟨_, hret', hc1, huB, hu', hgrab, _, hoth⟩
    · exact Or.inl hdead
    · have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun x => hfr _ (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st' μ' := by cases which <;> exact hc1
      rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
      · exact Or.inr (Or.inl ⟨⟨val, Or.inr (Or.inr (Or.inr (Or.inr ⟨hsnd, hv, hbits', ⟨st', u', hfc, hp', htok'⟩, hsub'⟩)))⟩, fun x hxc _ => hfr x hxc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨val, Or.inl ⟨hbits', ⟨st', u', hfc, hp', hcs', htok'⟩, hsub'⟩⟩, fun x hxc _ => hfr x hxc⟩))
    · rw [hph] at hbad; cases hbad
    · rw [hph] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · have hnext_mate : ∃ u' : CallV, μ.val (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) =
          .inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, u'))))) := by
        cases which
        · rcases hc2 with ⟨s2, hc2a, hp2a⟩
          rcases hp2a with h1 | h1 | h1
          · rcases callAt_idle_closed (by unfold ForallCallAt at hc2a; exact hc2a) (Or.inl h1) (.logic .A) with ⟨u', _, hu'⟩; exact ⟨u', hu'⟩
          · rcases callAt_idle_closed (by unfold ForallCallAt at hc2a; exact hc2a) (Or.inr h1) (.logic .A) with ⟨u', _, hu'⟩; exact ⟨u', hu'⟩
          · have hb := callState_phase_basic hc2a.1; rw [h1] at hb
            have hA := hc2a.2.1 .A; rw [hb.2.2.2.2.1] at hA; simp only [callRefVal, forallCallPorts] at hA; exfalso
            have hB : μ.val (.inr (.inl (emb (.inr (.inl (.c1, .logic .B)))))) = .inr (.inl (emb (.inr (.inl (.c2, .logic .A))))) := by rw [← hA, μ.prop]
            have hBs : μ.val (.inr (.inl (emb (.inr (.inl (.c1, .logic .B)))))) = .inr (.inl (emb (.inr (.inl (.c1, .logic .B))))) := (huB _).mpr rfl
            exact ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj (hBs.symm.trans hB))))))).1
        · rcases hc4 with ⟨s4, hc4a, hp4a⟩
          rcases hp4a with h1 | h1 | h1
          · rcases callAt_idle_closed (by unfold ForallCallAt at hc4a; exact hc4a) (Or.inl h1) (.logic .A) with ⟨u', _, hu'⟩; exact ⟨u', hu'⟩
          · rcases callAt_idle_closed (by unfold ForallCallAt at hc4a; exact hc4a) (Or.inr h1) (.logic .A) with ⟨u', _, hu'⟩; exact ⟨u', hu'⟩
          · have hb := callState_phase_basic hc4a.1; rw [h1] at hb
            have hA := hc4a.2.1 .A; rw [hb.2.2.2.2.1] at hA; simp only [callRefVal, forallCallPorts] at hA; exfalso
            have hB : μ.val (.inr (.inl (emb (.inr (.inl (.c3, .logic .B)))))) = .inr (.inl (emb (.inr (.inl (.c4, .logic .A))))) := by rw [← hA, μ.prop]
            have hBs : μ.val (.inr (.inl (emb (.inr (.inl (.c3, .logic .B)))))) = .inr (.inl (emb (.inr (.inl (.c3, .logic .B))))) := (huB _).mpr rfl
            exact ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj (hBs.symm.trans hB))))))).1
      rcases hnext_mate with ⟨u', hnm⟩
      have hne_nm : (if which then ForallCallIdx.c4 else ForallCallIdx.c2) ≠ .cb ∧
          (if which then ForallCallIdx.c4 else ForallCallIdx.c2) ≠ .p0 ∧
          (if which then ForallCallIdx.c4 else ForallCallIdx.c2) ≠ .p1 := by cases which <;> decide
      have hbits' := allBitsRest_congr hbits (fun v' b => hoth _
        (fun h => Sum.noConfusion (Sum.inr.inj h)) (fun h => Sum.noConfusion (Sum.inr.inj h))
        (by rw [hnm]; exact fun h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hoth _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (by rw [hnm]; exact fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun x => hoth _ (fun h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun h => hne_nm.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (by rw [hnm]; exact fun h => hne_nm.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hoth _ (fun h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun h => hne_nm.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (by rw [hnm]; exact fun h => hne_nm.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hoth _ (fun h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun h => hne_nm.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (by rw [hnm]; exact fun h => hne_nm.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (by rw [hnm]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (by rw [hnm]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hoth _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (by rw [hnm]; exact fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callExitBHint st) μ' := by cases which <;> exact hc1
      exact Or.inr (Or.inr (Or.inr ⟨hsnd, hv, hbits', ⟨_, hfc, hret'⟩, hsub', hu', hgrab, huB, hoth⟩))

/-- Step `ModRun` for `.forallVar` in Phase 1 (`.p1 val0 val`). -/
theorem modRun_step_forallVar_p1 {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val0 val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (hret_ne_bit : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')), ret ≠ .inr (.inr ⟨v', b⟩))
    (houter : OuterPortsSafe Φ emb μ)
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ModRun Φ (.forallVar v s0 s1 body) emb caller ret (.p1 val0 val) μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.forallVar v s0 s1 body) emb caller ret (.p1 val0 val) μ μ' := by
  have hembB := modEmbedded_forall_body hemb
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have hraw_all := modEmbedded_forall_raw hemb
  have lift2 {idx : ForallCallIdx} {ν : Matching (LowerCoreV Φ)}
      (hp : ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
      ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
    rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  have liftR {idx : ForallCallIdx} {ν : Matching (LowerCoreV Φ)}
      (hp : ∃ st, ForallCallAt emb caller ret idx st ν ∧ callPhase st = .liveReturned) :
      ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
    rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, Or.inr (Or.inr h)⟩
  have mkOutSub : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → OutsideForallSub emb x :=
    fun x hx hb => ⟨fun c => hx (.inl c), fun u => hx (.inr (.inl (.cb, u))),
      fun u => hx (.inr (.inl (.p0, u))), fun u => hx (.inr (.inl (.p1, u))),
      fun r => hx (.inr (.inr (.inl (.p0, r)))), fun r => hx (.inr (.inr (.inl (.p1, r)))),
      fun y => hx (.inr (.inr (.inr y))), hb⟩
  have mkOutIdx : ∀ (idx : ForallCallIdx), idx ≠ .cb → idx ≠ .p0 → idx ≠ .p1 → ∀ u : CallV,
      OutsideForallSub emb (.inr (.inl (emb (.inr (.inl (idx, u)))))) := fun idx h1 h2 h3 u =>
    ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
     fun _ h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => h3 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩
  have mkOutRaw : ∀ (ridx : ForallRawIdx), ridx ≠ .p0 → ridx ≠ .p1 → ∀ r : Raw4V,
      OutsideForallSub emb (.inr (.inl (emb (.inr (.inr (.inl (ridx, r))))))) := fun ridx h1 h2 r =>
    ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1,
     fun _ h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1,
     fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))),
     fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩
  rcases h with ⟨hc2, hc3, hc4, hr2, hr3, hcs1⟩ |
    ⟨hsnd1, hv1, hc1, hc3, hc4, hr3, hsub, hrp2⟩ |
    ⟨a1, hsnd1, ha1v, hc1, hc2, hc4, hr2, hr3, hcs3⟩ |
    ⟨a1, hsnd1, ha1v, hsnd3, hv3, hc1, hc2, hc3, hr2, hsub, hrp4⟩
  · -- Stage 1: c1 active
    rcases forallCallSub_p1_step (which := false) hemb houter (lift2 hc3) (lift2 hc2) (lift2 hc4) hr2 hr3 ih hcs1 hstep with
      hdead | ⟨⟨val', hcs1'⟩, hfr⟩ | ⟨⟨val', hd'⟩, hfr⟩ |
      ⟨hsnd1, hv1, hbits', hc1', hsub', hu', hgrab, huB, hoth⟩
    · exact Or.inl hdead
    · rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (by rcases hp2a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c2 (by decide) (by decide) (by decide) u)), hp2a⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (by rcases hp3a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c3 (by decide) (by decide) (by decide) u)), hp3a⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c4 (by decide) (by decide) (by decide) u)), hp4a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p2 (by decide) (by decide) r))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p3 (by decide) (by decide) r))
      exact Or.inr (Or.inl ⟨⟨.p1 val0 val', rfl, Or.inl ⟨hc2', hc3', hc4', hr2', hr3', hcs1'⟩⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c1, u)))) (mkOutSub x hx hb)⟩)
    · rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc2' := lift2 ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (by rcases hp2a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c2 (by decide) (by decide) (by decide) u)), hp2a⟩
      have hc3' := lift2 ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (by rcases hp3a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c3 (by decide) (by decide) (by decide) u)), hp3a⟩
      have hc4' := lift2 ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c4 (by decide) (by decide) (by decide) u)), hp4a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p2 (by decide) (by decide) r))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p3 (by decide) (by decide) r))
      exact Or.inr (Or.inl ⟨⟨.dead val', trivial, Or.inr (Or.inr ⟨false, hc3', hc2', hc4', hr2', hr3', hd'⟩)⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c1, u)))) (mkOutSub x hx hb)⟩)
    · -- c1.B grabs c2.A -> enters c2 (Stage 2 or c2 dead)
      rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hce := callV_enter (hc_call .c2) hc2a hp2a huB hgrab hu' hoth
      have hfr := hce.2.2.2.2.2
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (by rcases hp3a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3a⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hfr _
        (fun h => hm (.inr (.inl (.c1, .logic .B))) (Sum.inl.inj (Sum.inr.inj h)))
        (fun u h => hm (.inr (.inl (.c2, u))) (Sum.inl.inj (Sum.inr.inj h))))
      have hsafe2' := outerPortsSafe_forall_port hemb houter' hsub'.2.2.2.2.2.2.2 .p2 (fun ridx' hne' => by
        cases ridx'
        · exact ⟨lift2 hsub'.2.2.2.1, hsub'.2.2.2.2.2.1⟩
        · exact ⟨lift2 hsub'.2.2.2.2.1, hsub'.2.2.2.2.2.2.1⟩
        · exact absurd rfl hne'
        · exact ⟨lift2 hc4', hr3'⟩)
      have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x :=
        fun x hx _ => hfr x (hx (.inr (.inl (.c1, .logic .B)))) (fun u => hx (.inr (.inl (.c2, u))))
      rcases hp2a with hcl | hdi_2
      · rcases hce.2.2.2.1 hcl with hlive | hdead
        · exact Or.inr (Or.inl ⟨⟨.p1 val0 val, rfl, Or.inr (Or.inl ⟨hsnd1, hv1, hc1', hc3', hc4', hr3', hsub',
            ⟨hsafe2', Or.inl ⟨_, hce.1, hlive, ⟨.x0, hce.2.1⟩, hr2', hbits'⟩⟩⟩)⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inl ⟨liftR hc1', lift2 hc3', lift2 hc4', hr3', hsub',
            ⟨hsafe2', Or.inl ⟨_, hce.1, hdead, hce.2.2.1, ⟨.x0, hce.2.1⟩, hr2', hbits'⟩⟩⟩⟩, hframe⟩)
      · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inl ⟨liftR hc1', lift2 hc3', lift2 hc4', hr3', hsub',
          ⟨hsafe2', Or.inl ⟨_, hce.1, hce.2.2.2.2.1 hdi_2, hce.2.2.1, ⟨.x0, hce.2.1⟩, hr2', hbits'⟩⟩⟩⟩, hframe⟩)
  · -- Stage 2: c2 RawCallP1 (.f01 0, ret = c3.A)
    have hdisj2 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c2, u))) ≠ emb (.inr (.inr (.inl (.p2, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallP1_step (hc_call .c2) hraw_all.2.2.1 hdisj2
      (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) hrp2 hstep with
      hdead | ⟨hrp2', hfr⟩ | ⟨v', hd', hfr⟩ | ⟨_, hc2', hr2', hbits', hu', hgrab, _, hoth, huB⟩
    · exact Or.inl hdead
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1a⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (by rcases hp3a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3a⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp4a⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.p1 val0 val, rfl, Or.inr (Or.inl ⟨hsnd1, hv1, hc1', hc3', hc4', hr3', hsub', hrp2'⟩)⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c2, u)))) (fun r => hx (.inr (.inr (.inl (.p2, r))))) (hb v)⟩)
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc1' := liftR ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1a⟩
      have hc3' := lift2 ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (by rcases hp3a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3a⟩
      have hc4' := lift2 ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp4a⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hc1', hc3', hc4', hr3', hsub', hd'⟩⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c2, u)))) (fun r => hx (.inr (.inr (.inl (.p2, r))))) (hb v)⟩)
    · -- c2.B grabs c3.A -> enters c3 (Stage 3 or c3 dead)
      rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hce := callV_enter (hc_call .c3) hc3a hp3a huB hgrab hu' hoth
      have hfr := hce.2.2.2.2.2
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1a⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4a⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun x => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun x => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
        (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        (fun x => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x :=
        fun x hx _ => hfr x (hx (.inr (.inl (.c2, .logic .B)))) (fun u => hx (.inr (.inl (.c3, u))))
      rcases hp3a with hcl | hdi_3
      · rcases hce.2.2.2.1 hcl with hlive | hdead
        · exact Or.inr (Or.inl ⟨⟨.p1 val0 (Function.update val v true), rfl, Or.inr (Or.inr (Or.inl ⟨val, hsnd1, hv1, hc1', hc2', hc4', hr2', hr3',
            Or.inl ⟨rfl, hbits', ⟨_, .x0, hce.1, hlive, hce.2.1⟩, hsub'⟩⟩))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead (Function.update val v true), trivial, Or.inr (Or.inr ⟨true, liftR hc1', liftR hc2', lift2 hc4', hr2', hr3',
            Or.inl ⟨hbits', ⟨_, .x0, hce.1, hdead, hce.2.2.1, hce.2.1⟩, hsub'⟩⟩)⟩, hframe⟩)
      · exact Or.inr (Or.inl ⟨⟨.dead (Function.update val v true), trivial, Or.inr (Or.inr ⟨true, liftR hc1', liftR hc2', lift2 hc4', hr2', hr3',
          Or.inl ⟨hbits', ⟨_, .x0, hce.1, hce.2.2.2.2.1 hdi_3, hce.2.2.1, hce.2.1⟩, hsub'⟩⟩)⟩, hframe⟩)
  · -- Stage 3: c3 active
    rcases forallCallSub_p1_step (which := true) hemb houter (liftR hc1) (liftR hc2) (lift2 hc4) hr2 hr3 ih hcs3 hstep with
      hdead | ⟨⟨val', hcs3'⟩, hfr⟩ | ⟨⟨val', hd'⟩, hfr⟩ |
      ⟨hsnd3, hv3, hbits', hc3', hsub', hu', hgrab, huB, hoth⟩
    · exact Or.inl hdead
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c1 (by decide) (by decide) (by decide) u)), hp1a⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c2 (by decide) (by decide) (by decide) u)), hp2a⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c4 (by decide) (by decide) (by decide) u)), hp4a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p2 (by decide) (by decide) r))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p3 (by decide) (by decide) r))
      exact Or.inr (Or.inl ⟨⟨.p1 val0 val', rfl, Or.inr (Or.inr (Or.inl ⟨a1, hsnd1, ha1v, hc1', hc2', hc4', hr2', hr3', hcs3'⟩))⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c3, u)))) (mkOutSub x hx hb)⟩)
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hc1' := liftR ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c1 (by decide) (by decide) (by decide) u)), hp1a⟩
      have hc2' := liftR ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c2 (by decide) (by decide) (by decide) u)), hp2a⟩
      have hc4' := lift2 ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 (by rcases hp4a with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c4 (by decide) (by decide) (by decide) u)), hp4a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p2 (by decide) (by decide) r))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (mkOutRaw .p3 (by decide) (by decide) r))
      exact Or.inr (Or.inl ⟨⟨.dead val', trivial, Or.inr (Or.inr ⟨true, hc1', hc2', hc4', hr2', hr3', hd'⟩)⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c3, u)))) (mkOutSub x hx hb)⟩)
    · -- c3.B grabs c4.A -> enters c4 (Stage 4 or c4 dead)
      rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      have hce := callV_enter (hc_call .c4) hc4a hp4a huB hgrab hu' hoth
      have hfr := hce.2.2.2.2.2
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1a⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hfr _
        (fun h => hm (.inr (.inl (.c3, .logic .B))) (Sum.inl.inj (Sum.inr.inj h)))
        (fun u h => hm (.inr (.inl (.c4, u))) (Sum.inl.inj (Sum.inr.inj h))))
      have hsafe4' := outerPortsSafe_forall_port hemb houter' hsub'.2.2.2.2.2.2.2 .p3 (fun ridx' hne' => by
        cases ridx'
        · exact ⟨lift2 hsub'.2.2.2.1, hsub'.2.2.2.2.2.1⟩
        · exact ⟨lift2 hsub'.2.2.2.2.1, hsub'.2.2.2.2.2.2.1⟩
        · exact ⟨liftR hc2', hr2'⟩
        · exact absurd rfl hne')
      have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x :=
        fun x hx _ => hfr x (hx (.inr (.inl (.c3, .logic .B)))) (fun u => hx (.inr (.inl (.c4, u))))
      rcases hp4a with hcl | hdi_4
      · rcases hce.2.2.2.1 hcl with hlive | hdead
        · exact Or.inr (Or.inl ⟨⟨.p1 val0 val, rfl, Or.inr (Or.inr (Or.inr ⟨a1, hsnd1, ha1v, hsnd3, hv3, hc1', hc2', hc3', hr2', hsub',
            ⟨hsafe4', Or.inl ⟨_, hce.1, hlive, ⟨.x0, hce.2.1⟩, hr3', hbits'⟩⟩⟩))⟩, hframe⟩)
        · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inl ⟨liftR hc1', liftR hc2', liftR hc3', hr2', hsub',
            ⟨hsafe4', Or.inl ⟨_, hce.1, hdead, hce.2.2.1, ⟨.x0, hce.2.1⟩, hr3', hbits'⟩⟩⟩)⟩, hframe⟩)
      · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inl ⟨liftR hc1', liftR hc2', liftR hc3', hr2', hsub',
          ⟨hsafe4', Or.inl ⟨_, hce.1, hce.2.2.2.2.1 hdi_4, hce.2.2.1, ⟨.x0, hce.2.1⟩, hr3', hbits'⟩⟩⟩)⟩, hframe⟩)
  · -- Stage 4: c4 RawCallP1 (.f10 0, ret = ret) -> exits to ret with ModSplit.
    have hdisj4 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c4, u))) ≠ emb (.inr (.inr (.inl (.p3, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallP1_step (hc_call .c4) hraw_all.2.2.2 hdisj4
      (fun r h => (hemb.disj_ext (.inr (.inr (.inl (.p3, r))))).2 h.symm)
      hret_ne_bit hrp4 hstep with
      hdead | ⟨hrp4', hfr⟩ | ⟨v', hd', hfr⟩ | ⟨_, hc4', hr3', hbits', hu', hgrab, hmw, hoth, huB⟩
    · exact Or.inl hdead
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1a⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp2a⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (Or.inr (Or.inr hp3a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.p1 val0 val, rfl, Or.inr (Or.inr (Or.inr ⟨a1, hsnd1, ha1v, hsnd3, hv3, hc1', hc2', hc3', hr2', hsub', hrp4'⟩))⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c4, u)))) (fun r => hx (.inr (.inr (.inl (.p3, r))))) (hb v)⟩)
    · rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩
      have hc1' := liftR ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1a⟩
      have hc2' := liftR ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp2a⟩
      have hc3' := liftR ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (Or.inr (Or.inr hp3a)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr (Or.inl ⟨hc1', hc2', hc3', hr2', hsub', hd'⟩)⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c4, u)))) (fun r => hx (.inr (.inr (.inl (.p3, r))))) (hb v)⟩)
    · -- c4.B grabs ret; build ModSplit (.forallVar ...) and exit P1.
      have hmne : ∀ u : LowerModV (.forallVar v s0 s1 body), u ≠ .inr (.inl (.c4, .logic .B)) →
          μ.val (.inr (.inl (emb u))) ≠ ret → μ'.val (.inr (.inl (emb u))) = μ.val (.inr (.inl (emb u))) :=
        fun u h1 h2 => hoth _ (fun h => h1 (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (hemb.disj_ext u).2 (fun h => h2 (by rw [h, μ.prop]))
      rcases hc1 with ⟨s1', hc1a, hp1a⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc3 with ⟨s3, hc3a, hp3a⟩
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s1', forallCallAt_congr hc1a (callTok_none_of_idle_or_ret hc1a.1 (Or.inr (Or.inr hp1a))) (fun u => hmne (.inr (.inl (.c1, u)))
          (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
          (by rcases callAt_ret_closed (by unfold ForallCallAt at hc1a; exact hc1a) hp1a u with ⟨u', hu'⟩ | hu' | hu'
              · rw [hu']; exact (hemb.disj_ext _).2
              · rw [hu']; exact hemb.caller_ne_ret
              · rw [hu']; exact (hemb.disj_ext _).2)), hp1a⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 (Or.inr (Or.inr hp2a))) (fun u => hmne (.inr (.inl (.c2, u)))
          (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
          (by rcases callAt_ret_closed (by unfold ForallCallAt at hc2a; exact hc2a) hp2a u with ⟨u', hu'⟩ | hu' | hu'
              · rw [hu']; exact (hemb.disj_ext _).2
              · rw [hu']; exact (hemb.disj_ext _).2
              · rw [hu']; exact (hemb.disj_ext _).2)), hp2a⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s3, forallCallAt_congr hc3a (callTok_none_of_idle_or_ret hc3a.1 (Or.inr (Or.inr hp3a))) (fun u => hmne (.inr (.inl (.c3, u)))
          (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
          (by rcases callAt_ret_closed (by unfold ForallCallAt at hc3a; exact hc3a) hp3a u with ⟨u', hu'⟩ | hu' | hu'
              · rw [hu']; exact (hemb.disj_ext _).2
              · rw [hu']; exact (hemb.disj_ext _).2
              · rw [hu']; exact (hemb.disj_ext _).2)), hp3a⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hmne (.inr (.inr (.inl (.p2, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h))
        (by rcases hr2 with ⟨h1, h2, h3, h4⟩; cases r with
            | ent => rw [h1]; exact (hemb.disj_ext _).2
            | a => rw [← h1, μ.prop]; exact (hemb.disj_ext _).2
            | c => rw [h2]; exact (hemb.disj_ext _).2
            | out => rw [← h2, μ.prop]; exact (hemb.disj_ext _).2
            | sr s => dsimp only at h3 h4; cases s with
              | d => rw [h3]; exact (hemb.disj_ext _).2
              | a => rw [← h3, μ.prop]; exact (hemb.disj_ext _).2
              | b => rw [h4]; exact (hemb.disj_ext _).2
              | c => rw [← h4, μ.prop]; exact (hemb.disj_ext _).2))
      rcases hsub with ⟨hde, hbe, ⟨scb, hccb, hpcb⟩, ⟨sp0, hcp0, hpp0⟩, ⟨sp1, hcp1, hpp1⟩, hr0, hr1, hbd⟩
      have hde' : μ'.val (.inr (.inl (emb (.inl .de)))) = .inr (.inl (emb (.inl .di))) := by
        rw [hmne (.inl .de) (fun h => Sum.noConfusion h) (by rw [hde]; exact (hemb.disj_ext _).2)]; exact hde
      have hbe' : μ'.val (.inr (.inl (emb (.inl .be)))) = .inr (.inl (emb (.inl .bi))) := by
        rw [hmne (.inl .be) (fun h => Sum.noConfusion h) (by rw [hbe]; exact (hemb.disj_ext _).2)]; exact hbe
      have hcb' : ∃ st, ForallCallAt emb caller ret .cb st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨scb, forallCallAt_congr hccb (callTok_none_of_idle_or_ret hccb.1 (by rcases hpcb with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hmne (.inr (.inl (.cb, u))) (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
            (by rcases callAt_idle_closed (by unfold ForallCallAt at hccb; exact hccb) hpcb u with ⟨u', _, hu'⟩
                rw [hu']; exact (hemb.disj_ext _).2)), hpcb⟩
      have hp0' : ∃ st, ForallCallAt emb caller ret .p0 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨sp0, forallCallAt_congr hcp0 (callTok_none_of_idle_or_ret hcp0.1 (by rcases hpp0 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hmne (.inr (.inl (.p0, u))) (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
            (by rcases callAt_idle_closed (by unfold ForallCallAt at hcp0; exact hcp0) hpp0 u with ⟨u', _, hu'⟩
                rw [hu']; exact (hemb.disj_ext _).2)), hpp0⟩
      have hp1' : ∃ st, ForallCallAt emb caller ret .p1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨sp1, forallCallAt_congr hcp1 (callTok_none_of_idle_or_ret hcp1.1 (by rcases hpp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hmne (.inr (.inl (.p1, u))) (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
            (by rcases callAt_idle_closed (by unfold ForallCallAt at hcp1; exact hcp1) hpp1 u with ⟨u', _, hu'⟩
                rw [hu']; exact (hemb.disj_ext _).2)), hpp1⟩
      have hr0' := raw4Rest_congr hr0 (fun r => hmne (.inr (.inr (.inl (.p0, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h))
        (by rcases hr0 with ⟨h1, h2, h3, h4⟩; cases r with
            | ent => rw [h1]; exact (hemb.disj_ext _).2
            | a => rw [← h1, μ.prop]; exact (hemb.disj_ext _).2
            | c => rw [h2]; exact (hemb.disj_ext _).2
            | out => rw [← h2, μ.prop]; exact (hemb.disj_ext _).2
            | sr s => dsimp only at h3 h4; cases s with
              | d => rw [h3]; exact (hemb.disj_ext _).2
              | a => rw [← h3, μ.prop]; exact (hemb.disj_ext _).2
              | b => rw [h4]; exact (hemb.disj_ext _).2
              | c => rw [← h4, μ.prop]; exact (hemb.disj_ext _).2))
      have hr1' := raw4Rest_congr hr1 (fun r => hmne (.inr (.inr (.inl (.p1, r)))) (fun h => Sum.noConfusion (Sum.inr.inj h))
        (by rcases hr1 with ⟨h1, h2, h3, h4⟩; cases r with
            | ent => rw [h1]; exact (hemb.disj_ext _).2
            | a => rw [← h1, μ.prop]; exact (hemb.disj_ext _).2
            | c => rw [h2]; exact (hemb.disj_ext _).2
            | out => rw [← h2, μ.prop]; exact (hemb.disj_ext _).2
            | sr s => dsimp only at h3 h4; cases s with
              | d => rw [h3]; exact (hemb.disj_ext _).2
              | a => rw [← h3, μ.prop]; exact (hemb.disj_ext _).2
              | b => rw [h4]; exact (hemb.disj_ext _).2
              | c => rw [← h4, μ.prop]; exact (hemb.disj_ext _).2))
      have hbd' := modIdle_congr hbd (fun x => hmne (.inr (.inr (.inr x))) (fun h => Sum.noConfusion (Sum.inr.inj h))
        (by rcases modIdle_closed hembB hbd x with ⟨x', _, hx'⟩; rw [hx']; exact (hemb.disj_ext _).2))
      have hsp : ModSplit Φ (.forallVar v s0 s1 body) emb caller ret μ' :=
        ⟨hde', hbe', fun idx => by cases idx; exact hcb'; exact hc1'; exact hc2'; exact hc3'; exact hc4'; exact hp0'; exact hp1',
         fun ridx => by cases ridx; exact hr0'; exact hr1'; exact hr2'; exact hr3', hbd'⟩
      exact Or.inr (Or.inr (Or.inl ⟨val0, val, Function.update val v false, rfl,
        ⟨a1, val, hsnd1, ha1v, hsnd3, hv3, rfl⟩, hsp, hbits', hu', hgrab, hmw, hoth, huB⟩))

/-- Step `ModRun` for `.forallVar` in Phase 2 (`.p2 val`). -/
theorem modRun_step_forallVar_p2 {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (h : ModRun Φ (.forallVar v s0 s1 body) emb caller ret (.p2 val) μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.forallVar v s0 s1 body) emb caller ret (.p2 val) μ μ' := by
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have lift2 {idx : ForallCallIdx} {ν : Matching (LowerCoreV Φ)}
      (hp : ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty)) :
      ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
    rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  have liftR {idx : ForallCallIdx} {ν : Matching (LowerCoreV Φ)}
      (hp : ∃ st, ForallCallAt emb caller ret idx st ν ∧ callPhase st = .liveReturned) :
      ∃ st, ForallCallAt emb caller ret idx st ν ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) := by
    rcases hp with ⟨st, hc, h⟩; exact ⟨st, hc, Or.inr (Or.inr h)⟩
  rcases h with ⟨hsub, hst⟩
  have keepSub (hfr : ∀ x : LowerModV (.forallVar v s0 s1 body),
      (∀ u, x ≠ .inr (.inl (.c1, u))) → (∀ u, x ≠ .inr (.inl (.c2, u))) →
      (∀ u, x ≠ .inr (.inl (.c3, u))) → (∀ u, x ≠ .inr (.inl (.c4, u))) →
      μ'.val (.inr (.inl (emb x))) = μ.val (.inr (.inl (emb x)))) :
      ForallSubIdle emb caller ret μ' :=
    forallSubIdle_congr hsub
      (fun c => hfr (.inl c) (fun _ h => Sum.noConfusion h) (fun _ h => Sum.noConfusion h) (fun _ h => Sum.noConfusion h) (fun _ h => Sum.noConfusion h))
      (fun u => hfr (.inr (.inl (.cb, u))) (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1))
      (fun u => hfr (.inr (.inl (.p0, u))) (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1))
      (fun u => hfr (.inr (.inl (.p1, u))) (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1))
      (fun r => hfr (.inr (.inr (.inl (.p0, r)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      (fun r => hfr (.inr (.inr (.inl (.p1, r)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      (fun y => hfr (.inr (.inr (.inr y))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
  rcases hst with ⟨hbits, ⟨s1', u, hc1, hp1, htok⟩, ⟨s2, hc2, hp2⟩, ⟨s3, hc3, hp3⟩, ⟨s4, hc4, hp4⟩, hr2, hr3⟩ |
    ⟨⟨s1', hc1, hp1⟩, ⟨s3, hc3, hp3⟩, ⟨s4, hc4, hp4⟩, hr3, hrp2⟩ |
    ⟨hbits, ⟨s1', hc1, hp1⟩, ⟨s2, hc2, hp2⟩, ⟨s3, u, hc3, hp3, htok⟩, ⟨s4, hc4, hp4⟩, hr2, hr3⟩ |
    ⟨⟨s1', hc1, hp1⟩, ⟨s2, hc2, hp2⟩, ⟨s3, hc3, hp3⟩, hr2, hrp4⟩
  · -- 1. c1 liveUnwind -> c2 RawCallP2
    have hcs := callState_phase_basic hc1.1; rw [hp1] at hcs
    rcases callV_step_quiet (hc_call .c1) hc1 htok hcs.2.1 (Or.inr (Or.inr (Or.inl hp1))) hstep with
      hdead | ⟨st', u', hc1', htok', hcs', hok, hfr⟩ | ⟨_, ⟨st', hc1', hp1'⟩, hu_c2A, hfr⟩ |
      ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact Or.inl hdead
    · have hsub' := keepSub (fun x h1 _ _ _ => hfr _ (fun u h => h1 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (Or.inr (Or.inr hp2)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (Or.inr (Or.inr hp3)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x :=
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c1, u))))
      rw [hp1] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
      · exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inl ⟨hbits', ⟨st', u', hc1', hp', htok'⟩, hc2', hc3', hc4', hr2', hr3'⟩⟩⟩, hframe⟩)
      · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨false, liftR hc3', liftR hc2', liftR hc4', hr2', hr3',
          Or.inl ⟨hbits', ⟨st', u', hc1', hp', hcs', htok'⟩, hsub'⟩⟩)⟩, hframe⟩)
    · have hsub' := keepSub (fun x h1 h2 _ _ => hfr _ (fun h => h2 (.logic .A) (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun u h => h1 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (Or.inr (Or.inr hp3)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hfr _
        (fun h => hm (.inr (.inl (.c2, .logic .A))) (Sum.inl.inj (Sum.inr.inj h)))
        (fun u h => hm (.inr (.inl (.c1, u))) (Sum.inl.inj (Sum.inr.inj h))))
      have hsafe2' := outerPortsSafe_forall_port hemb houter' hsub'.2.2.2.2.2.2.2 .p2 (fun ridx' hne' => by
        cases ridx'
        · exact ⟨lift2 hsub'.2.2.2.1, hsub'.2.2.2.2.2.1⟩
        · exact ⟨lift2 hsub'.2.2.2.2.1, hsub'.2.2.2.2.2.2.1⟩
        · exact absurd rfl hne'
        · exact ⟨liftR hc4', hr3'⟩)
      dsimp only [ForallCallAt, forallCallPorts] at hc2
      have ⟨hc2', htok2', _, hp2'⟩ := callAt_unwind hc2 hp2 hu_c2A (fun u huA => hfr _
        (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inl ⟨⟨st', hc1', hp1'⟩, hc3', hc4', hr3',
        ⟨hsafe2', _, hc2', hp2', ⟨.A, htok2'⟩, hr2', hbits'⟩⟩)⟩⟩,
        fun x hx _ => hfr x (hx (.inr (.inl (.c2, .logic .A)))) (fun u => hx (.inr (.inl (.c1, u))))⟩)
    · rw [hp1] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rw [hp1] at hbad; cases hbad
  · -- 2. c2 RawCallP2 -> c3 liveUnwind
    have hdisj2 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c2, u))) ≠ emb (.inr (.inr (.inl (.p2, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallP2_step (hc_call .c2) hdisj2 hrp2 hstep with
      hdead | ⟨hrp2', hfr⟩ | ⟨hd', hfr⟩ | ⟨⟨s2', hc2', hp2'⟩, hu_c3A, hr2', hbits', hfr⟩
    · exact Or.inl hdead
    · have hsub' := keepSub (fun x _ h2 _ _ => hfr _ (fun u h => h2 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (Or.inr (Or.inr hp3)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inl ⟨hc1', hc3', hc4', hr3', hrp2'⟩)⟩⟩,
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c2, u))))⟩)
    · have hsub' := keepSub (fun x _ h2 _ _ => hfr _ (fun u h => h2 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' := lift2 ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc3' := liftR ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (Or.inr (Or.inr hp3)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hc4' := liftR ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inl ⟨hc1', hc3', hc4', hr3', hsub', hd'⟩⟩,
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c2, u))))⟩)
    · have hsub' := keepSub (fun x _ h2 h3 _ => hfr _ (fun h => h3 (.logic .A) (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun u h => h2 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      dsimp only [ForallCallAt, forallCallPorts] at hc3
      have ⟨hc3', htok3', _, hp3'⟩ := callAt_unwind hc3 hp3 hu_c3A (fun u huA => hfr _
        (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inr (Or.inl ⟨hbits', hc1', ⟨s2', hc2', hp2'⟩,
        ⟨_, .A, hc3', hp3', htok3'⟩, hc4', hr2', hr3'⟩))⟩⟩,
        fun x hx _ => hfr x (hx (.inr (.inl (.c3, .logic .A)))) (fun u => hx (.inr (.inl (.c2, u))))⟩)
  · -- 3. c3 liveUnwind -> c4 RawCallP2
    have hcs := callState_phase_basic hc3.1; rw [hp3] at hcs
    rcases callV_step_quiet (hc_call .c3) hc3 htok hcs.2.1 (Or.inr (Or.inr (Or.inl hp3))) hstep with
      hdead | ⟨st', u', hc3', htok', hcs', hok, hfr⟩ | ⟨_, ⟨st', hc3', hp3'⟩, hu_c4A, hfr⟩ |
      ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact Or.inl hdead
    · have hsub' := keepSub (fun x _ _ h3 _ => hfr _ (fun u h => h3 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ callPhase st = .liveReturned :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 (Or.inr (Or.inr hp4)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp4⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hframe : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → μ'.val x = μ.val x :=
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c3, u))))
      rw [hp3] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
      · exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inr (Or.inl ⟨hbits', hc1', hc2', ⟨st', u', hc3', hp', htok'⟩, hc4', hr2', hr3'⟩))⟩⟩, hframe⟩)
      · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨true, lift2 hc1', lift2 hc2', liftR hc4', hr2', hr3',
          Or.inl ⟨hbits', ⟨st', u', hc3', hp', hcs', htok'⟩, hsub'⟩⟩)⟩, hframe⟩)
    · have hsub' := keepSub (fun x _ _ h3 h4 => hfr _ (fun h => h4 (.logic .A) (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
        (fun u h => h3 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      have houter' : OuterPortsSafe Φ emb μ' := outerPortsSafe_congr houter (fun m hm => hfr _
        (fun h => hm (.inr (.inl (.c4, .logic .A))) (Sum.inl.inj (Sum.inr.inj h)))
        (fun u h => hm (.inr (.inl (.c3, u))) (Sum.inl.inj (Sum.inr.inj h))))
      have hsafe4' := outerPortsSafe_forall_port hemb houter' hsub'.2.2.2.2.2.2.2 .p3 (fun ridx' hne' => by
        cases ridx'
        · exact ⟨lift2 hsub'.2.2.2.1, hsub'.2.2.2.2.2.1⟩
        · exact ⟨lift2 hsub'.2.2.2.2.1, hsub'.2.2.2.2.2.2.1⟩
        · exact ⟨lift2 hc2', hr2'⟩
        · exact absurd rfl hne')
      dsimp only [ForallCallAt, forallCallPorts] at hc4
      have ⟨hc4', htok4', _, hp4'⟩ := callAt_unwind hc4 hp4 hu_c4A (fun u huA => hfr _
        (fun h => huA (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
        (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
      exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inr (Or.inr ⟨hc1', hc2', ⟨st', hc3', hp3'⟩, hr2',
        ⟨hsafe4', _, hc4', hp4', ⟨.A, htok4'⟩, hr3', hbits'⟩⟩))⟩⟩,
        fun x hx _ => hfr x (hx (.inr (.inl (.c4, .logic .A)))) (fun u => hx (.inr (.inl (.c3, u))))⟩)
    · rw [hp3] at hbad; rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rw [hp3] at hbad; cases hbad
  · -- 4. c4 RawCallP2 -> exits to ret with ModIdle.
    have hdisj4 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c4, u))) ≠ emb (.inr (.inr (.inl (.p3, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallP2_step (hc_call .c4) hdisj4 hrp4 hstep with
      hdead | ⟨hrp4', hfr⟩ | ⟨hd', hfr⟩ | ⟨⟨s4', hc4', hp4'⟩, hu_ret, hr3', hbits', hfr⟩
    · exact Or.inl hdead
    · have hsub' := keepSub (fun x _ _ _ h4 => hfr _ (fun u h => h4 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (by rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      exact Or.inr (Or.inl ⟨⟨.p2 val, rfl, ⟨hsub', Or.inr (Or.inr (Or.inr ⟨hc1', hc2', hc3', hr2', hrp4'⟩))⟩⟩,
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c4, u))))⟩)
    · have hsub' := keepSub (fun x _ _ _ h4 => hfr _ (fun u h => h4 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' := lift2 ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc2' := lift2 ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hc3' := lift2 ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (by rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inl ⟨hc1', hc2', hc3', hr2', hsub', hd'⟩)⟩,
        fun x hx _ => hfr x (fun u => hx (.inr (.inl (.c4, u))))⟩)
    · have hsub' := keepSub (fun x _ _ _ h4 => hfr _ (hemb.disj_ext x).2 (fun u h => h4 u (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
      have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 (by rcases hp1 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (hemb.disj_ext _).2 (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp1⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 (by rcases hp2 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (hemb.disj_ext _).2 (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp2⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty) :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 (by rcases hp3 with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          (fun u => hfr _ (hemb.disj_ext _).2 (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)), hp3⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (hemb.disj_ext _).2 (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
      rcases hsub' with ⟨hde', hbe', hcb', hp0', hp1', hr0', hr1', hbd'⟩
      have hidle : ModIdle Φ (.forallVar v s0 s1 body) emb caller ret μ' :=
        ⟨hde', hbe', fun idx => by cases idx; exact hcb'; exact hc1'; exact hc2'; exact hc3'; exact ⟨s4', hc4', hp4'⟩; exact hp0'; exact hp1',
         fun ridx => by cases ridx; exact hr0'; exact hr1'; exact hr2'; exact hr3', hbd'⟩
      exact Or.inr (Or.inr (Or.inr ⟨val, rfl, hidle, hbits', hu_ret,
        fun x hxr hx => hfr x hxr (fun u => hx (.inr (.inl (.c4, u))))⟩))

/-- Step `ModRun` for `.forallVar` in dead mode (`.dead val`). -/
theorem modRun_step_forallVar_dead {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {val : Fin Φ.qprefix.length → Bool}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (houter : OuterPortsSafe Φ emb μ)
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ModRun Φ (.forallVar v s0 s1 body) emb caller ret (.dead val) μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.forallVar v s0 s1 body) emb caller ret (.dead val) μ μ' := by
  have hc_call := fun idx => modEmbedded_forall_call hemb idx
  have hraw_all := modEmbedded_forall_raw hemb
  have mkOutSub : ∀ x, (∀ u, x ≠ .inr (.inl (emb u))) → (∀ v' b, x ≠ .inr (.inr ⟨v', b⟩)) → OutsideForallSub emb x :=
    fun x hx hb => ⟨fun c => hx (.inl c), fun u => hx (.inr (.inl (.cb, u))),
      fun u => hx (.inr (.inl (.p0, u))), fun u => hx (.inr (.inl (.p1, u))),
      fun r => hx (.inr (.inr (.inl (.p0, r)))), fun r => hx (.inr (.inr (.inl (.p1, r)))),
      fun y => hx (.inr (.inr (.inr y))), hb⟩
  have mkOutIdx : ∀ (idx : ForallCallIdx), idx ≠ .cb → idx ≠ .p0 → idx ≠ .p1 → ∀ u : CallV,
      OutsideForallSub emb (.inr (.inl (emb (.inr (.inl (idx, u)))))) := fun idx h1 h2 h3 u =>
    ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
     fun _ h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => h3 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1,
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩
  have mkOutRaw : ∀ (ridx : ForallRawIdx), ridx ≠ .p0 → ridx ≠ .p1 → ∀ r : Raw4V,
      OutsideForallSub emb (.inr (.inl (emb (.inr (.inr (.inl (ridx, r))))))) := fun ridx h1 h2 r =>
    ⟨fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))),
     fun _ h => h1 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1,
     fun _ h => h2 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1,
     fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))),
     fun _ _ h => Sum.noConfusion (Sum.inr.inj h)⟩
  rcases h with ⟨⟨s1', hc1, hp1⟩, ⟨s3, hc3, hp3⟩, ⟨s4, hc4, hp4⟩, hr3, hsub, hd2⟩ |
    ⟨⟨s1', hc1, hp1⟩, ⟨s2, hc2, hp2⟩, ⟨s3, hc3, hp3⟩, hr2, hsub, hd4⟩ |
    ⟨which, ho, hc2, hc4, hr2, hr3, hdsub⟩
  · -- 1. c2 dead
    have hdisj2 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c2, u))) ≠ emb (.inr (.inr (.inl (.p2, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallDead_step (hc_call .c2) hraw_all.2.2.1 hdisj2 hd2 hstep with hdead | ⟨v', hd2', hfr⟩
    · exact Or.inl hdead
    · have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 hp1) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 hp3) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3⟩
      have hc4' : ∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s4, forallCallAt_congr hc4 (callTok_none_of_idle_or_ret hc4.1 hp4) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp4⟩
      have hr3' := raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inl ⟨hc1', hc3', hc4', hr3', hsub', hd2'⟩⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c2, u)))) (fun r => hx (.inr (.inr (.inl (.p2, r))))) (hb v)⟩)
  · -- 2. c4 dead
    have hdisj4 : ∀ (u : CallV) (r : Raw4V), emb (.inr (.inl (.c4, u))) ≠ emb (.inr (.inr (.inl (.p3, r)))) :=
      fun _ _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj h))
    rcases rawCallDead_step (hc_call .c4) hraw_all.2.2.2 hdisj4 hd4 hstep with hdead | ⟨v', hd4', hfr⟩
    · exact Or.inl hdead
    · have hc1' : ∃ st, ForallCallAt emb caller ret .c1 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s1', forallCallAt_congr hc1 (callTok_none_of_idle_or_ret hc1.1 hp1) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp1⟩
      have hc2' : ∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s2, forallCallAt_congr hc2 (callTok_none_of_idle_or_ret hc2.1 hp2) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp2⟩
      have hc3' : ∃ st, ForallCallAt emb caller ret .c3 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :=
        ⟨s3, forallCallAt_congr hc3 (callTok_none_of_idle_or_ret hc3.1 hp3) (fun u => hfr _
          (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h))), hp3⟩
      have hr2' := raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
        (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
        (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      have hsub' := forallSubIdle_congr hsub
        (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
          (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => ForallCallIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))) (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => ForallRawIdx.noConfusion (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))).1)
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
      exact Or.inr (Or.inl ⟨⟨.dead v', trivial, Or.inr (Or.inl ⟨hc1', hc2', hc3', hr2', hsub', hd4'⟩)⟩,
        fun x hx hb => hfr x (fun u => hx (.inr (.inl (.c4, u)))) (fun r => hx (.inr (.inr (.inl (.p3, r))))) (hb v)⟩)
  · -- 3. c1/c3 dead + ForallSub dead
    have hne_c_sub : (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .cb ∧
        (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p0 ∧
        (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .p1 := by cases which <;> decide
    have hne_o_sub : (if which then ForallCallIdx.c1 else ForallCallIdx.c3) ≠ .cb ∧
        (if which then ForallCallIdx.c1 else ForallCallIdx.c3) ≠ .p0 ∧
        (if which then ForallCallIdx.c1 else ForallCallIdx.c3) ≠ .p1 := by cases which <;> decide
    have hne_c_o : (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠
        (if which then ForallCallIdx.c1 else ForallCallIdx.c3) := by cases which <;> decide
    have hne_c_24 : (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .c2 ∧
        (if which then ForallCallIdx.c3 else ForallCallIdx.c1) ≠ .c4 := by cases which <;> decide
    have hc_c : CallEmbedded (lowerHT Φ)
        (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
        (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
        (.inr (.inl (emb (.inl .de))))
        (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
        (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) := by
      cases which; exact hc_call .c1; exact hc_call .c3
    have keep_outer (hfr : ∀ x,
        (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
        OutsideForallSub emb x → μ'.val x = μ.val x) :
        (∃ st, ForallCallAt emb caller ret (if which then .c1 else .c3) st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
        (∃ st, ForallCallAt emb caller ret .c2 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
        (∃ st, ForallCallAt emb caller ret .c4 st μ' ∧ (callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned)) ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p2, r))))) μ' ∧
        Raw4Rest (fun r => emb (.inr (.inr (.inl (.p3, r))))) μ' := by
      rcases ho with ⟨so, hco, hpo⟩; rcases hc2 with ⟨s2, hc2a, hp2a⟩; rcases hc4 with ⟨s4, hc4a, hp4a⟩
      exact ⟨⟨so, forallCallAt_congr hco (callTok_none_of_idle_or_ret hco.1 hpo)
          (fun u => hfr _ (fun _ h => hne_c_o.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx _ hne_o_sub.1 hne_o_sub.2.1 hne_o_sub.2.2 u)), hpo⟩,
        ⟨s2, forallCallAt_congr hc2a (callTok_none_of_idle_or_ret hc2a.1 hp2a)
          (fun u => hfr _ (fun _ h => hne_c_24.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c2 (by decide) (by decide) (by decide) u)), hp2a⟩,
        ⟨s4, forallCallAt_congr hc4a (callTok_none_of_idle_or_ret hc4a.1 hp4a)
          (fun u => hfr _ (fun _ h => hne_c_24.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1)
            (mkOutIdx .c4 (by decide) (by decide) (by decide) u)), hp4a⟩,
        raw4Rest_congr hr2 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (mkOutRaw .p2 (by decide) (by decide) r)),
        raw4Rest_congr hr3 (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (mkOutRaw .p3 (by decide) (by decide) r))⟩
    rcases hdsub with ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hsub⟩ |
      ⟨⟨st, hc, hph⟩, v0', hsub⟩ |
      ⟨hbits, ⟨st, u, hc, hph, hcs, htok⟩, hsub⟩ |
      ⟨⟨st, hc, hph⟩, hsub⟩ | hsub
    · -- 3a. cIdx deadInside quiet + ForallSubIdle
      have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
          (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
          (.inr (.inl (emb (.inl .de))))
          (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
          (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
        cases which <;> exact hc
      rcases callV_step_quiet hc_c hc' htok hcs (Or.inr (Or.inr (Or.inr hph))) hstep with
        hdead | ⟨st', u', hc1, htok', hcs', hok, hfr⟩ | ⟨hbad, _⟩ |
        ⟨hph', hc1, _, hu', hgrab, _, hoth⟩ | ⟨hbad, _⟩
      · exact Or.inl hdead
      · have hk := keep_outer (fun x hxc _ => hfr x hxc)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hsub' := forallSubIdle_congr hsub (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun x => hfr _ (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun x => hfr _ (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun x => hfr _ (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st' μ' := by cases which <;> exact hc1
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inl ⟨hbits', ⟨st', u', hfc, hp', hcs', htok'⟩, hsub'⟩⟩)⟩,
          fun x hx _ => hfr x (fun u => hx (.inr (.inl (if which then .c3 else .c1, u))))⟩)
      · rw [hph] at hbad; cases hbad
      · rcases hph' with ⟨hbad, _⟩ | ⟨_, hdw1⟩
        · rw [hph] at hbad; cases hbad
        · have hse := forallSub_enter hemb hsub hbits hgrab hu' hoth
          have hfr : ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
              OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx => hse.2 x (hxc (.logic .E)) (hx.1 .de) (hx.1 .di)
          have hk := keep_outer hfr
          have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callCallP1Hint st) μ' := by cases which <;> exact hc1
          exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
            Or.inr (Or.inl ⟨⟨_, hfc, hdw1⟩, val, hse.1⟩)⟩)⟩,
            fun x hx hb => hfr x (fun u => hx (.inr (.inl (if which then .c3 else .c1, u)))) (mkOutSub x hx hb)⟩)
      · rw [hph] at hbad; cases hbad
    · -- 3b. cIdx deadWaitP1 + ForallSubP1
      rcases forallSubP1_step hemb houter hc2 hc4 hr2 hr3 ho ih hsub hstep with
        hdead | ⟨⟨val', hsub'⟩, hfr⟩ | ⟨⟨val', hd'⟩, hfr⟩ |
        ⟨_, _, hsp', hbits', hu', hgrab, huB, hoth⟩
      · exact Or.inl hdead
      · have hk := keep_outer (fun x _ hx => hfr x hx)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _ (mkOutIdx _ hne_c_sub.1 hne_c_sub.2.1 hne_c_sub.2.2 u))
        exact Or.inr (Or.inl ⟨⟨.dead val', trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inl ⟨⟨st, hc', hph⟩, v0', hsub'⟩)⟩)⟩,
          fun x hx hb => hfr x (mkOutSub x hx hb)⟩)
      · have hk := keep_outer (fun x _ hx => hfr x hx)
        exact Or.inr (Or.inl ⟨⟨.dead val', trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩)⟩,
          fun x hx hb => hfr x (mkOutSub x hx hb)⟩)
      · have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
            (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
            (.inr (.inl (emb (.inl .de))))
            (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
            (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
          cases which <;> exact hc
        have hretC := callV_retP1 hc_c hc' (Or.inr hph) huB hgrab hu' hoth
        have hfr : ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
            OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx =>
          hretC.2.2.2.2.2 x (by cases which; exact hx.2.2.1 (.logic .B); exact hx.2.2.2.1 (.logic .B)) hxc
        have hk := keep_outer hfr
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callIntHint (callRetP1Hint st) .O) μ' := by cases which <;> exact hretC.1
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inl ⟨hbits', ⟨_, .o0, hfc, hretC.2.2.2.2.1 hph, hretC.2.2.1, hretC.2.1⟩, hsp'⟩))⟩)⟩,
          fun x hx hb => hfr x (fun u => hx (.inr (.inl (if which then .c3 else .c1, u)))) (mkOutSub x hx hb)⟩)
    · -- 3c. cIdx deadInside returned + ForallSubSplit
      have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
          (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
          (.inr (.inl (emb (.inl .de))))
          (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
          (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
        cases which <;> exact hc
      rcases callV_step_returned hc_c hc' htok hcs (Or.inr hph) hstep with
        hdead | ⟨st', u', hc1, htok', hcs', hok, hfr⟩ | ⟨st2, hc2', hph2, huDe, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_outer (fun x hxc _ => hfr x hxc)
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hsub' := forallSubSplit_congr hsub (fun x => hfr _ (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun x => hfr _ (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun x => hfr _ (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun x => hfr _ (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun r => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun x => hfr _ (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st' μ' := by cases which <;> exact hc1
        rw [hph] at hok; cases hp' : callPhase st' <;> rw [hp'] at hok <;> try cases hok
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inl ⟨hbits', ⟨st', u', hfc, hp', hcs', htok'⟩, hsub'⟩))⟩)⟩,
          fun x hx _ => hfr x (fun u => hx (.inr (.inl (if which then .c3 else .c1, u))))⟩)
      · have hfr' : ∀ x, (∀ u : CallV, x ≠ .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u)))))) →
            OutsideForallSub emb x → μ'.val x = μ.val x := fun x hxc hx => hfr x (hx.1 .de) hxc
        have hk := keep_outer hfr'
        have hbits' := allBitsRest_congr hbits (fun v' b => hfr _ (fun h => Sum.noConfusion (Sum.inr.inj h))
          (fun _ h => Sum.noConfusion (Sum.inr.inj h)))
        have hsub' := forallSub_p2_enter hsub hbits' huDe
          (fun c hc' => hfr _ (fun h => hc' (Sum.inl.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
            (fun _ h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))
          (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => hne_c_sub.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => hne_c_sub.2.1.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun u => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => hne_c_sub.2.2.symm (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).1))
          (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun r => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
          (fun x => hfr _ (fun h => Sum.noConfusion (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))
            (fun _ h => Sum.noConfusion (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h))))))
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) st2 μ' := by cases which <;> exact hc2'
        rcases hph2 with ⟨hbad, _⟩ | ⟨_, hdw2⟩
        · rw [hph] at hbad; cases hbad
        · exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st2, hfc, hdw2⟩, hsub'⟩)))⟩)⟩,
            fun x hx hb => hfr' x (fun u => hx (.inr (.inl (if which then .c3 else .c1, u)))) (mkOutSub x hx hb)⟩)
    · -- 3d. cIdx deadWaitP2 + ForallSubP2
      rcases forallSubP2_step hemb houter hc2 hc4 hr2 hr3 hsub hstep with
        hdead | ⟨hsub', hfr⟩ | ⟨hd', hfr⟩ | ⟨hsub', hbits', huO, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_outer (fun x _ hx => hfr x hx)
        have htok : callTok st = none := by have hb := callState_phase_basic hc.1; rw [hph] at hb; exact hb.1
        have hc' := forallCallAt_congr hc htok (fun u => hfr _ (mkOutIdx _ hne_c_sub.1 hne_c_sub.2.1 hne_c_sub.2.2 u))
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨st, hc', hph⟩, hsub'⟩)))⟩)⟩,
          fun x hx hb => hfr x (mkOutSub x hx hb)⟩)
      · have hk := keep_outer (fun x _ hx => hfr x hx)
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩)⟩,
          fun x hx hb => hfr x (mkOutSub x hx hb)⟩)
      · have hc' : CallAt (fun u => .inr (.inl (emb (.inr (.inl (if which then .c3 else .c1, u))))))
            (if which then .inr (.inl (emb (.inr (.inl (.c2, .logic .B))))) else caller)
            (.inr (.inl (emb (.inl .de))))
            (.inr (.inl (emb (.inr (.inl (if which then .p1 else .p0, .logic .B))))))
            (.inr (.inl (emb (.inr (.inl (if which then .c4 else .c2, .logic .A)))))) st μ := by
          cases which <;> exact hc
        have ⟨hc1, htok1, hcs1, _, hdi⟩ := callAt_retP2 hc' (Or.inr hph) huO (fun u hu => hfr _
          (fun h => hu (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (hemb.inj (Sum.inl.inj (Sum.inr.inj h)))))).2)
          (mkOutIdx _ hne_c_sub.1 hne_c_sub.2.1 hne_c_sub.2.2 u))
        have hk := keep_outer (fun x hxc hx => hfr x (hxc (.logic .O)) hx)
        have hfc : ForallCallAt emb caller ret (if which then .c3 else .c1) (callRetP2Hint st) μ' := by cases which <;> exact hc1
        exact Or.inr (Or.inl ⟨⟨.dead val, trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inl ⟨hbits', ⟨_, .O, hfc, hdi hph, hcs1, htok1⟩, hsub'⟩⟩)⟩,
          fun x hx hb => hfr x (hx (.inr (.inl (if which then .c3 else .c1, .logic .O)))) (mkOutSub x hx hb)⟩)
    · -- 3e. ForallSubDead
      rcases forallSubDead_step hemb houter hc2 hc4 hr2 hr3 ih hsub hstep with hdead | ⟨⟨val', hd'⟩, hfr⟩
      · exact Or.inl hdead
      · have hk := keep_outer (fun x _ hx => hfr x hx)
        exact Or.inr (Or.inl ⟨⟨.dead val', trivial, Or.inr (Or.inr ⟨which, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr hd')))⟩)⟩,
          fun x hx hb => hfr x (mkOutSub x hx hb)⟩)

/-- Step `ModRun` for `.forallVar` across all modes. -/
theorem modRun_step_forallVar {Φ : QBF} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {emb : LowerModV (.forallVar v s0 s1 body) → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : ModEmbedded Φ (.forallVar v s0 s1 body) emb caller ret)
    (hret_ne_bit : ∀ (v' : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v')), ret ≠ .inr (.inr ⟨v', b⟩))
    (houter : OuterPortsSafe Φ emb μ)
    (ih : ∀ {modeB : ModMode Φ.qprefix.length},
      OuterPortsSafe Φ (fun x => emb (.inr (.inr (.inr x)))) μ →
      ModRun Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ →
      ModStepResult Φ body (fun x => emb (.inr (.inr (.inr x))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .E))))))
        (.inr (.inl (emb (.inr (.inl (.cb, .logic .O)))))) modeB μ μ')
    (h : ModRun Φ (.forallVar v s0 s1 body) emb caller ret mode μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    ModStepResult Φ (.forallVar v s0 s1 body) emb caller ret mode μ μ' := by
  cases mode with
  | p1 val0 val => exact modRun_step_forallVar_p1 hemb hret_ne_bit houter ih h hstep
  | p2 val => exact modRun_step_forallVar_p2 hemb houter h hstep
  | dead val => exact modRun_step_forallVar_dead hemb houter ih h hstep

/-- Main module step theorem: by structural induction on `M`, every `HTStep` from `ModRun`
    satisfies `ModStepResult`. -/
theorem modRun_step {Φ : QBF} : ∀ (M : Prog Φ.qprefix.length)
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {mode : ModMode Φ.qprefix.length}
    {μ μ' : Matching (LowerCoreV Φ)},
    ModEmbedded Φ M emb caller ret →
    (∀ (v : Fin Φ.qprefix.length) (b : BitV (bitLen Φ v)), ret ≠ .inr (.inr ⟨v, b⟩)) →
    OuterPortsSafe Φ emb μ →
    ModRun Φ M emb caller ret mode μ →
    HTStep (lowerHT Φ) μ μ' →
    ModStepResult Φ M emb caller ret mode μ μ'
  | .noop, _, _, _, _, _, _, hemb, hret, _, h, hstep =>
    modRun_step_noop hemb hret h hstep
  | .fail, _, _, _, _, _, _, hemb, _, _, h, hstep =>
    modRun_step_fail hemb h hstep
  | .port _ _ _, _, _, _, _, _, _, hemb, hret, _, h, hstep =>
    modRun_step_port hemb hret h hstep
  | .choice m0 m1, _, _, _, _, _, _, hemb, hret, houter, h, hstep =>
    modRun_step_choice hemb houter hret
      (fun h0 hr0 => modRun_step m0 (modEmbedded_choice_left hemb)
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) h0 hr0 hstep)
      (fun h1 hr1 => modRun_step m1 (modEmbedded_choice_right hemb)
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) h1 hr1 hstep)
      h hstep
  | .seq2 m0 m1, _, _, _, _, _, _, hemb, hret, houter, h, hstep =>
    modRun_step_seq2 hemb houter
      (fun h0 hr0 => modRun_step m0 (modEmbedded_seq2_left hemb)
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) h0 hr0 hstep)
      (fun h1 hr1 => modRun_step m1 (modEmbedded_seq2_right hemb) hret h1 hr1 hstep)
      h hstep
  | .forallVar _ _ _ body, _, _, _, _, _, _, hemb, hret, houter, h, hstep =>
    modRun_step_forallVar hemb hret houter
      (fun hB hrB => modRun_step body (modEmbedded_forall_body hemb)
        (fun _ _ h => Sum.noConfusion (Sum.inr.inj h)) hB hrB hstep)
      h hstep

/-! ### Section 4: Global soundness invariant and `lower_soundness` -/

/-- Any matching agreeing with `modPartner M` on `emb` satisfies `ModIdle`. -/
theorem modIdle_of_partner {Φ : QBF} : ∀ (M : Prog Φ.qprefix.length)
    {emb : LowerModV M → LowerModV (lowerCompileProg Φ)}
    {caller ret : LowerCoreV Φ} {μ : Matching (LowerCoreV Φ)},
    (∀ u : LowerModV M, μ.val (.inr (.inl (emb u))) = .inr (.inl (emb (modPartner M u)))) →
    ModIdle Φ M emb caller ret μ
  | .noop, _, _, _, _, h => h NoopV.ent
  | .fail, _, _, _, _, h => ⟨h FailV.ent, h FailV.om, ⟨h (FailV.sink .d), h (FailV.sink .b)⟩⟩
  | .port _ _ _, _, _, _, _, h =>
    ⟨⟨0, callAt_init _ _ _ _ _ (fun u => h (.inl u)), Or.inl (by decide)⟩,
     ⟨h (.inr .ent), h (.inr .c), h (.inr (.sr .d)), h (.inr (.sr .b))⟩⟩
  | .choice m0 m1, _, _, _, _, h =>
    ⟨h (.inl .ent), h (.inl .out),
     modIdle_of_partner m0 (fun u => h (.inr (.inl u))),
     modIdle_of_partner m1 (fun u => h (.inr (.inr u)))⟩
  | .seq2 m0 m1, _, _, _, _, h =>
    ⟨⟨0, callAt_init _ _ _ _ _ (fun u => h (.inl u)), Or.inl (by decide)⟩,
     modIdle_of_partner m0 (fun u => h (.inr (.inl u))),
     modIdle_of_partner m1 (fun u => h (.inr (.inr u)))⟩
  | .forallVar _ _ _ body, _, _, _, _, h =>
    ⟨h (.inl .de), h (.inl .be),
     fun idx => ⟨0, callAt_init _ _ _ _ _ (fun u => h (.inr (.inl (idx, u)))), Or.inl (by decide)⟩,
     fun ridx => ⟨h (.inr (.inr (.inl (ridx, .ent)))), h (.inr (.inr (.inl (ridx, .c)))),
       h (.inr (.inr (.inl (ridx, .sr .d)))), h (.inr (.inr (.inl (ridx, .sr .b))))⟩,
     modIdle_of_partner body (fun u => h (.inr (.inr (.inr u))))⟩

/-- Global soundness invariant for `lowerHT Φ` starting from `lowerStart Φ`. -/
def SoundInv (Φ : QBF) (μ : Matching (LowerCoreV Φ)) : Prop :=
  Φ.eval = true ∨
  BitDead Φ μ ∨
  (HTUniqueAt μ (.inl .src) ∧
    μ.val (.inl .fin) = .inl .fin0 ∧
    AllBitsRest Φ (fun _ => false) μ ∧
    ModIdle Φ (lowerCompileProg Φ) id (.inl .src) (.inl .fin) μ) ∨
  (μ.val (.inl .fin) = .inl .fin0 ∧
    ∃ mode, (∀ v0 v1, mode = .p1 v0 v1 → v0 = fun _ => false) ∧
      (∀ v1, mode ≠ .p2 v1) ∧
      ModRun Φ (lowerCompileProg Φ) id (.inl .src) (.inl .fin) mode μ)

theorem soundInv_start (Φ : QBF) : SoundInv Φ (lowerStart Φ) := by
  refine Or.inr (Or.inr (Or.inl ⟨?_, rfl, fun _ _ => rfl, modIdle_of_partner (lowerCompileProg Φ) (fun _ => rfl)⟩))
  intro x
  constructor
  · intro hx
    rcases x with r | u | ⟨v, b⟩
    · cases r with
      | src => rfl
      | fin => exact LowerRootV.noConfusion (Sum.inl.inj hx)
      | fin0 => exact LowerRootV.noConfusion (Sum.inl.inj hx)
    · exact absurd (Sum.inl.inj (Sum.inr.inj hx)) (modPartner_ne (lowerCompileProg Φ) u)
    · have h1 : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b = b := by
        have := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hx))
        exact eq_of_heq this.2
      exact absurd h1 (bitPartner_ne (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b)
  · intro hx; subst hx; rfl

theorem soundInv_step {Φ : QBF} {μ μ' : Matching (LowerCoreV Φ)}
    (hinv : SoundInv Φ μ) (hstep : HTStep (lowerHT Φ) μ μ') :
    SoundInv Φ μ' := by
  rcases hinv with hev | hdead | ⟨hu, hfin, hbits, hidle⟩ | ⟨hfin, mode, hp1_0, hno_p2, hrun⟩
  · exact Or.inl hev
  · exact Or.inr (Or.inl (bitDead_step hdead hstep))
  · -- Start -> Running
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    change w ∈ (lowerHTNode Φ (.inl .src)).outs at hw_out
    simp only [lowerHTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    have hme := modRun_enter (modEmbedded_root Φ) hidle hbits (outerPortsSafe_root Φ μ) hu hws hu' hoth
    have hfin' : μ'.val (.inl .fin) = .inl .fin0 := by
      rw [hme.2 (.inl .fin) (fun h => LowerRootV.noConfusion (Sum.inl.inj h)) (fun _ h => Sum.noConfusion h)]; exact hfin
    rcases hme.1 with hp1 | hd
    · exact Or.inr (Or.inr (Or.inr ⟨hfin', .p1 (fun _ => false) (fun _ => false),
        fun _ _ h => (ModMode.p1.inj h).1.symm, fun _ h => ModMode.noConfusion h, hp1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hfin', .dead (fun _ => false),
        fun _ _ h => ModMode.noConfusion h, fun _ h => ModMode.noConfusion h, hd⟩))
  · -- Running -> step via modRun_step
    rcases modRun_step (lowerCompileProg Φ) (modEmbedded_root Φ)
        (fun _ _ h => Sum.noConfusion h) (outerPortsSafe_root Φ μ) hrun hstep with
      hdead | ⟨⟨mode', hok, hrun'⟩, hfr⟩ | ⟨v0, v1, v2, heq, hsnd, _⟩ | ⟨v1, heq, _⟩
    · exact Or.inr (Or.inl hdead)
    · have hfin' : μ'.val (.inl .fin) = .inl .fin0 := by
        rw [hfr (.inl .fin) (fun _ h => Sum.noConfusion h) (fun _ _ h => Sum.noConfusion h)]; exact hfin
      cases mode with
      | p1 v0 v1 =>
        have hv0 := hp1_0 v0 v1 rfl
        cases mode' with
        | p1 v0' v1' =>
          subst hok
          exact Or.inr (Or.inr (Or.inr ⟨hfin', .p1 v0' v1',
            fun _ _ h => (ModMode.p1.inj h).1 ▸ hv0, fun _ h => ModMode.noConfusion h, hrun'⟩))
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inr (Or.inr ⟨hfin', .dead v1',
            fun _ _ h => ModMode.noConfusion h, fun _ h => ModMode.noConfusion h, hrun'⟩))
      | p2 v1 => exact absurd rfl (hno_p2 v1)
      | dead v1 =>
        cases mode' with
        | p1 _ _ => exact False.elim hok
        | p2 _ => exact False.elim hok
        | dead v1' =>
          exact Or.inr (Or.inr (Or.inr ⟨hfin', .dead v1',
            fun _ _ h => ModMode.noConfusion h, fun _ h => ModMode.noConfusion h, hrun'⟩))
    · have hv0 := hp1_0 v0 v1 heq
      subst hv0
      exact Or.inl ((lowerModSound_compileProg_iff Φ).mp ⟨v2, hsnd⟩)
    · exact absurd heq (hno_p2 v1)

theorem soundInv_stable {Φ : QBF} {μ : Matching (LowerCoreV Φ)}
    (hinv : SoundInv Φ μ) (hst : HTStable (lowerHT Φ) μ) :
    Φ.eval = true := by
  rcases hinv with hev | hdead | ⟨hu, _, _, hidle⟩ | ⟨hfin, mode, _, _, hrun⟩
  · exact hev
  · exact absurd hst (bitDead_not_stable hdead)
  · have hmw := modIdle_ent_wants (modEmbedded_root Φ) hidle
    exact absurd hst (ht_not_stable_of_matchedWants hu hmw)
  · exfalso
    refine modRun_not_stable (modEmbedded_root Φ) hrun (fun _ _ _ => ?_) hst
    left; rw [hfin]; simp [lowerHT, htGraphOfOriented, lowerHTNode, HTNode.outs, optToList]

/-- Soundness of the degree-`(2k + 1)` core HT-graph reduction:
    if a core-stable matching is reachable from `lowerStart Φ`, then `Φ.eval = true`. -/
theorem lower_soundness (Φ : QBF) :
    (∃ μ', HTReachable (lowerHT Φ) (lowerStart Φ) μ' ∧ HTStable (lowerHT Φ) μ') →
    Φ.eval = true := by
  rintro ⟨μ', hreach, hst⟩
  have hinv : SoundInv Φ μ' := by
    clear hst
    induction hreach with
    | refl => exact soundInv_start Φ
    | tail _ hstep ih => exact soundInv_step ih hstep
  exact soundInv_stable hinv hst

end Roommates.Convergence.ReachQBFLower
