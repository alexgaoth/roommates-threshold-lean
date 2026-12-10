import Convergence.ReachTargetForestCore

/-!
# Reachability Dynamics for Target Reachability with Independent High-Degree Vertices (`k ≥ 2`)

Proves `reach_target_forest_iff`: for every 3-CNF formula `φ : Formula` and every `k ≥ 2`, the
`k`-stable matching `forestTarget φ k` is reachable from `forestStart φ k` via `k`-blocking steps
in `(forestGraph φ hk, forestProfile φ hk)` if and only if `φ.Satisfiable`.

Soundness (`forest_sound`) preserves the invariant `SoundInv`. Completeness (`forest_complete`)
constructs an explicit three-phase `k`-blocking path of length `2 * φ.numVars + 4 * φ.clauses.length`
(using `Classical.choice` to choose one satisfied literal occurrence per clause).
-/

namespace Roommates.Convergence.ReachTargetForest

open Roommates
open Roommates.Convergence
open Roommates.Complexity

section Ranks

variable (φ : Formula) {k : ℕ} (hk : 2 ≤ k)

theorem rank_padA_padB (pid : PadId φ k) :
    (forestProfile φ hk).rank (.inr (pid, false)) (.inr (pid, true)) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp [forestList, idxOfDec]

theorem rank_padB_padA (pid : PadId φ k) :
    (forestProfile φ hk).rank (.inr (pid, true)) (.inr (pid, false)) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp [forestList, idxOfDec]

theorem rank_var_mate (v : Fin φ.numVars) (pol s : Bool) :
    (forestProfile φ hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, pol, !s))) = 1 := by
  cases s
  · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
    simp [forestList, idxOfDec]
  · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
    simp [forestList, idxOfDec]

theorem rank_var_opp (v : Fin φ.numVars) (pol s : Bool) :
    (forestProfile φ hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, !pol, !s))) = k + 1 := by
  have hne : (!pol) ≠ pol := by cases pol <;> decide
  cases s
  · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
    simp only [forestList, Bool.not_false]
    have h1 : Sum.inl (Sum.inl (v, !pol, true)) ∈
        ([Sum.inl (Sum.inl (v, pol, true))] ++
         (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, false), t), false)) ++
         [Sum.inl (Sum.inl (v, !pol, true))] : List (ForestV φ k)) := by simp
    have hnot : Sum.inl (Sum.inl (v, !pol, true)) ∉
        ([Sum.inl (Sum.inl (v, pol, true))] ++
         (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, false), t), false)) :
         List (ForestV φ k)) := by simp [hne]
    rw [idxOfDec_append_of_mem h1, idxOfDec_append_of_notMem hnot]
    simp [idxOfDec]; omega
  · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
    simp only [forestList, Bool.not_true]
    have hnot : Sum.inl (Sum.inl (v, !pol, false)) ∉
        ([Sum.inl (Sum.inl (v, pol, false))] ++
         (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, true), t), false)) :
         List (ForestV φ k)) := by simp [hne]
    rw [idxOfDec_append_of_notMem hnot]
    simp [idxOfDec]; omega

theorem rank_clX_lit (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, false, j)))
      (.inl (.inl ((φ.clauses[c] j).1, (φ.clauses[c] j).2, false))) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp [forestList, idxOfDec]

theorem rank_clX_nextY (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, false, j))) (.inl (.inr (c, true, next3 j))) = 2 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp [forestList, idxOfDec]

theorem rank_clX_sameY (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, false, j))) (.inl (.inr (c, true, j))) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp only [forestList]
  have hnot : Sum.inl (Sum.inr (c, true, j)) ∉
      ([Sum.inl (Sum.inl ((φ.clauses[c] j).1, (φ.clauses[c] j).2, false)),
        Sum.inl (Sum.inr (c, true, next3 j))] ++
       (List.finRange (k - 2)).map (fun t => .inr (.inr (.inr (.inl ((c, j), t))), false)) :
       List (ForestV φ k)) := by simp [(next3_ne j).symm]
  rw [idxOfDec_append_of_notMem hnot]
  simp [idxOfDec]; omega

theorem rank_clY_prevX (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, true, j))) (.inl (.inr (c, false, prev3 j))) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp [forestList, idxOfDec]

theorem rank_clY_sameX (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, true, j))) (.inl (.inr (c, false, j))) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestList])]
  simp only [forestList]
  have hnot : Sum.inl (Sum.inr (c, false, j)) ∉
      ([Sum.inl (Sum.inr (c, false, prev3 j))] ++
       (List.finRange (k - 1)).map (fun t => .inr (.inr (.inr (.inr ((c, j), t))), false)) :
       List (ForestV φ k)) := by simp [(prev3_ne j).symm]
  rw [idxOfDec_append_of_notMem hnot]
  simp [idxOfDec]; omega

private theorem length_occBlocks (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (l : List (Fin φ.clauses.length × Fin 3)) :
    (l.flatMap fun o =>
      ([.inl (.inr (o.1, false, o.2))] ++
       (List.finRange (k - 1)).map (fun t =>
         (Sum.inr (.inr (.inl (o, t)), false) : ForestV φ k)))).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_cons, List.length_nil, ih]
    have : 0 + 1 + (k - 1) = k := by omega
    rw [this, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem idxOfDec_occBlocks (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (o : Fin φ.clauses.length × Fin 3) :
    ∀ {l : List (Fin φ.clauses.length × Fin 3)}, o ∈ l →
      idxOfDec (.inl (.inr (o.1, false, o.2)) : ForestV φ k)
        (l.flatMap fun x =>
          [.inl (.inr (x.1, false, x.2))] ++
          (List.finRange (k - 1)).map (fun t => .inr (.inr (.inl (x, t)), false))) =
        idxOfDec o l * k
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.flatMap_cons, idxOfDec]
    by_cases hxo : x = o
    · subst hxo; simp [idxOfDec]
    · have hmem : o ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxo)
      have hnot : (Sum.inl (Sum.inr (o.1, false, o.2)) : ForestV φ k) ∉
          ([.inl (.inr (x.1, false, x.2))] ++
           (List.finRange (k - 1)).map (fun t => .inr (.inr (.inl (x, t)), false))) := by
        simp only [List.mem_append, List.mem_singleton, List.mem_map, not_or, not_exists, not_and]
        refine ⟨fun heq => ?_, fun _ _ heq => by cases heq⟩
        simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at heq
        exact hxo (Prod.ext heq.1.symm heq.2.2.symm)
      rw [if_neg hxo, idxOfDec_append_of_notMem hnot, idxOfDec_occBlocks φ hk o hmem]
      simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
      have : 1 + (k - 1) = k := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem rank_var_clX {v : Fin φ.numVars} {pol : Bool} {c : Fin φ.clauses.length} {j : Fin 3}
    (hlit : φ.clauses[c] j = (v, pol)) :
    (forestProfile φ hk).rank (.inl (.inl (v, pol, false))) (.inl (.inr (c, false, j))) =
      (idxOfDec (c, j) (litOccs φ v pol) + 1) * k + 2 := by
  have ho : (c, j) ∈ litOccs φ v pol := (mem_litOccs φ v pol (c, j)).2 hlit
  have hmem : Sum.inl (Sum.inr (c, false, j)) ∈ forestList φ k (.inl (.inl (v, pol, false))) := by
    simp only [forestList, List.mem_append, List.mem_flatMap]
    right; exact ⟨(c, j), ho, by simp⟩
  rw [rank_eq_idxOfDec_add_one φ hk hmem]
  simp only [forestList]
  have hnot : (Sum.inl (Sum.inr (c, false, j)) : ForestV φ k) ∉
      ([.inl (.inl (v, pol, true))] ++
       (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, false), t), false)) ++
       [.inl (.inl (v, !pol, true))]) := by simp
  rw [idxOfDec_append_of_notMem hnot, idxOfDec_occBlocks φ hk (c, j) ho]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  have : 1 + (k - 1) + 1 = k + 1 := by omega
  rw [this, Nat.add_mul, Nat.one_mul]; omega

theorem rank_self_var_false (v : Fin φ.numVars) (pol : Bool) :
    (forestProfile φ hk).rank (.inl (.inl (v, pol, false))) (.inl (.inl (v, pol, false))) =
      ((litOccs φ v pol).length + 1) * k + 2 := by
  rw [(forestProfile φ hk).rank_self, forestGraph_degree_eq φ hk]
  simp only [forestList, List.length_append, List.length_singleton, List.length_map,
    List.length_finRange, length_occBlocks φ hk]
  have : 1 + (k - 1) + 1 = k + 1 := by omega
  rw [this, Nat.add_mul, Nat.one_mul]; omega

theorem rank_self_var_true (v : Fin φ.numVars) (pol : Bool) :
    (forestProfile φ hk).rank (.inl (.inl (v, pol, true))) (.inl (.inl (v, pol, true))) = k + 2 := by
  rw [(forestProfile φ hk).rank_self, forestGraph_degree_eq φ hk]
  simp [forestList]; omega

theorem rank_self_clX (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, false, j))) (.inl (.inr (c, false, j))) = k + 2 := by
  rw [(forestProfile φ hk).rank_self, forestGraph_degree_eq φ hk]
  simp [forestList]; omega

theorem rank_self_clY (c : Fin φ.clauses.length) (j : Fin 3) :
    (forestProfile φ hk).rank (.inl (.inr (c, true, j))) (.inl (.inr (c, true, j))) = k + 2 := by
  rw [(forestProfile φ hk).rank_self, forestGraph_degree_eq φ hk]
  simp [forestList]; omega

end Ranks

section Soundness

variable (φ : Formula) {k : ℕ} (hk : 2 ≤ k)

/-- All pad chains `pA pid ↔ pB pid` are matched to each other. -/
def PadsFrozen (μ : Matching (ForestV φ k)) : Prop :=
  ∀ pid : PadId φ k, μ.val (.inr (pid, false)) = .inr (pid, true)

/-- Variable `v` is in its initial cross-matched configuration. -/
def VarInit (μ : Matching (ForestV φ k)) (v : Fin φ.numVars) : Prop :=
  ∀ pol s : Bool, μ.val (.inl (.inl (v, pol, s))) = .inl (.inl (v, !pol, !s))

/-- Literal `(v, pol)` is locked to its parallel mate `(v, pol, F) ↔ (v, pol, T)`. -/
def VarLocked (μ : Matching (ForestV φ k)) (v : Fin φ.numVars) (pol : Bool) : Prop :=
  ∀ s : Bool, μ.val (.inl (.inl (v, pol, s))) = .inl (.inl (v, pol, !s))

/-- Clause `c` is in its initial `clX c j ↔ clY c j` configuration. -/
def ClInit (μ : Matching (ForestV φ k)) (c : Fin φ.clauses.length) : Prop :=
  ∀ j : Fin 3, μ.val (.inl (.inr (c, false, j))) = .inl (.inr (c, true, j))

/-- Soundness invariant preserved by every `k`-blocking step from `forestStart φ k`. -/
def SoundInv (μ : Matching (ForestV φ k)) : Prop :=
  PadsFrozen φ μ ∧
  ∃ α : Fin φ.numVars → Bool,
    (∀ v, VarInit φ μ v ∨ VarLocked φ μ v (!α v)) ∧
    (∀ c, ClInit φ μ c ∨ ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2 ∧
      ¬ VarInit φ μ (φ.clauses[c] j).1)

private theorem PadsFrozen.apply_padB {μ : Matching (ForestV φ k)} (hp : PadsFrozen φ μ)
    (pid : PadId φ k) : μ.val (.inr (pid, true)) = .inr (pid, false) := by
  rw [← hp pid, μ.2]

private theorem ClInit.apply_clY {μ : Matching (ForestV φ k)} {c : Fin φ.clauses.length}
    (hc : ClInit φ μ c) (j : Fin 3) :
    μ.val (.inl (.inr (c, true, j))) = .inl (.inr (c, false, j)) := by
  rw [← hc j, μ.2]

private theorem VarLocked.not_varInit {μ : Matching (ForestV φ k)} {v : Fin φ.numVars} {pol : Bool}
    (hl : VarLocked φ μ v pol) : ¬ VarInit φ μ v := by
  intro hi
  have h1 := hl false; have h2 := hi pol false
  rw [h1] at h2; cases pol <;> simp at h2

private theorem not_endpoint_of_rank_one {μ : Matching (ForestV φ k)} {i j u : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j)
    (hu : (forestProfile φ hk).rank u (μ.val u) = 1) : u ≠ i ∧ u ≠ j := by
  rcases hb with ⟨hadj, _, hi, hj⟩
  constructor
  · rintro rfl; have hpos := (forestProfile φ hk).rank_pos u j hadj; omega
  · rintro rfl; have hpos := (forestProfile φ hk).rank_pos u i hadj.symm; omega

private theorem blockingMove_apply_of_rank_one {μ : Matching (ForestV φ k)} {i j u : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j)
    (hu : (forestProfile φ hk).rank u (μ.val u) = 1)
    (hmu : (forestProfile φ hk).rank (μ.val u) u = 1) :
    (blockingMove μ ((forestGraph φ hk).ne_of_adj hb.1) hb.2.1).val u = μ.val u := by
  have h1 := not_endpoint_of_rank_one φ hk hb hu
  have h2 := not_endpoint_of_rank_one φ hk hb (u := μ.val u) (by rw [μ.2 u]; exact hmu)
  have hmi : u ≠ μ.val i := fun h => h2.1 (by rw [h, μ.2])
  have hmj : u ≠ μ.val j := fun h => h2.2 (by rw [h, μ.2])
  exact blockingMove_apply_other μ _ _ h1.1 h1.2 hmi hmj

private theorem padsFrozen_not_endpoint {μ : Matching (ForestV φ k)} (hp : PadsFrozen φ μ)
    {i j : ForestV φ k} (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j)
    (pid : PadId φ k) (b : Bool) : Sum.inr (pid, b) ≠ i ∧ Sum.inr (pid, b) ≠ j := by
  refine not_endpoint_of_rank_one φ hk hb ?_
  cases b
  · rw [hp pid]; exact rank_padA_padB φ hk pid
  · rw [hp.apply_padB φ pid]; exact rank_padB_padA φ hk pid

private theorem padsFrozen_step {μ : Matching (ForestV φ k)} (hp : PadsFrozen φ μ)
    {i j : ForestV φ k} (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j) :
    PadsFrozen φ (blockingMove μ ((forestGraph φ hk).ne_of_adj hb.1) hb.2.1) := by
  intro pid
  rw [blockingMove_apply_of_rank_one φ hk hb]
  · exact hp pid
  · rw [hp pid]; exact rank_padA_padB φ hk pid
  · rw [hp pid]; exact rank_padB_padA φ hk pid

private theorem varLocked_step {μ : Matching (ForestV φ k)} {v : Fin φ.numVars} {pol : Bool}
    (hl : VarLocked φ μ v pol) {i j : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j) :
    VarLocked φ (blockingMove μ ((forestGraph φ hk).ne_of_adj hb.1) hb.2.1) v pol := by
  intro s
  rw [blockingMove_apply_of_rank_one φ hk hb]
  · exact hl s
  · rw [hl s]; exact rank_var_mate φ hk v pol s
  · rw [hl s]; simpa using rank_var_mate φ hk v pol (!s)

private theorem isKBlockingPair_symm {μ : Matching (ForestV φ k)} {i j : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ i j) :
    IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ j i := by
  rcases hb with ⟨hadj, hne, h1, h2⟩
  refine ⟨hadj.symm, fun h => hne (by rw [← h, μ.2]), h2, h1⟩

private theorem block_of_varInit_endpoint {μ : Matching (ForestV φ k)} (hp : PadsFrozen φ μ)
    {v : Fin φ.numVars} (hv : VarInit φ μ v) {pol s : Bool} {b : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ
      (.inl (.inl (v, pol, s))) b) : b = .inl (.inl (v, pol, !s)) := by
  rcases hb with ⟨hadj, hne, h1, _⟩
  rw [hv pol s, rank_var_opp φ hk v pol s] at h1
  have hmem : b ∈ forestList φ k (.inl (.inl (v, pol, s))) := hadj
  cases s
  · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map,
      List.mem_flatMap] at hmem
    rcases hmem with (((rfl | ⟨t, _, rfl⟩) | rfl) | ⟨o, ho, rfl | ⟨t, _, rfl⟩⟩)
    · rfl
    · exact absurd rfl (padsFrozen_not_endpoint φ hk hp ⟨hadj, hne, by rw [hv pol false, rank_var_opp φ hk]; exact h1, ‹_›⟩ _ false).2
    · exact absurd (hv pol false) hne
    · have hlit := (mem_litOccs φ v pol o).mp ho
      rw [rank_var_clX φ hk hlit] at h1; omega
    · exact absurd rfl (padsFrozen_not_endpoint φ hk hp ⟨hadj, hne, by rw [hv pol false, rank_var_opp φ hk]; exact h1, ‹_›⟩ _ false).2
  · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at hmem
    rcases hmem with (rfl | ⟨t, _, rfl⟩) | rfl
    · rfl
    · exact absurd rfl (padsFrozen_not_endpoint φ hk hp ⟨hadj, hne, by rw [hv pol true, rank_var_opp φ hk]; exact h1, ‹_›⟩ _ false).2
    · exact absurd (hv pol true) hne

private theorem clInit_broken_witness {μ : Matching (ForestV φ k)} (hp : PadsFrozen φ μ)
    {c : Fin φ.clauses.length} (hc : ClInit φ μ c) {isY : Bool} {idx : Fin 3} {b : ForestV φ k}
    (hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ
      (.inl (.inr (c, isY, idx))) b) :
    isY = false ∧ b = .inl (.inl ((φ.clauses[c] idx).1, (φ.clauses[c] idx).2, false)) := by
  have hmem : b ∈ forestList φ k (.inl (.inr (c, isY, idx))) := hb.1
  rcases hb with ⟨hadj, hne, h1, h2⟩
  cases isY
  · simp only [forestList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hmem
    rcases hmem with ((rfl | rfl) | ⟨t, _, rfl⟩) | rfl
    · exact ⟨rfl, rfl⟩
    · rw [hc idx, rank_clX_nextY φ hk, rank_clX_sameY φ hk] at h1; omega
    · exact absurd rfl (padsFrozen_not_endpoint φ hk hp ⟨hadj, hne, h1, h2⟩ _ false).2
    · exact absurd (hc idx) hne
  · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at hmem
    rcases hmem with (rfl | ⟨t, _, rfl⟩) | rfl
    · rw [hc (prev3 idx), rank_clX_sameY φ hk] at h2
      have hr := rank_clX_nextY φ hk c (prev3 idx)
      rw [next3_prev3] at hr; omega
    · exact absurd rfl (padsFrozen_not_endpoint φ hk hp ⟨hadj, hne, h1, h2⟩ _ false).2
    · exact absurd (hc.apply_clY φ idx) hne

theorem soundInv_start : SoundInv φ (forestStart φ k) := by
  refine ⟨fun _ => rfl, fun _ => false, ?_, ?_⟩
  · intro v; left; intro pol s; rfl
  · intro c; left; intro j; rfl

theorem soundInv_step {μ μ' : Matching (ForestV φ k)}
    (hinv : SoundInv φ μ) (hstep : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ μ') :
    SoundInv φ μ' := by
  rcases hinv with ⟨hp, α, hvar, hcl⟩
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  set μ' := blockingMove μ ((forestGraph φ hk).ne_of_adj hb.1) hb.2.1
  refine ⟨padsFrozen_step φ hk hp hb, ?_⟩
  by_cases hcaseA : ∃ v₀ pol₀ s₀, VarInit φ μ v₀ ∧
      (i = .inl (.inl (v₀, pol₀, s₀)) ∨ j = .inl (.inl (v₀, pol₀, s₀)))
  · rcases hcaseA with ⟨v₀, pol₀, s₀, hv₀, hij⟩
    have hpair : (i = .inl (.inl (v₀, pol₀, s₀)) ∧ j = .inl (.inl (v₀, pol₀, !s₀))) ∨
        (j = .inl (.inl (v₀, pol₀, s₀)) ∧ i = .inl (.inl (v₀, pol₀, !s₀))) := by
      rcases hij with rfl | rfl
      · left; exact ⟨rfl, block_of_varInit_endpoint φ hk hp hv₀ hb⟩
      · right; exact ⟨rfl, block_of_varInit_endpoint φ hk hp hv₀ (isKBlockingPair_symm φ hk hb)⟩
    have htouch : ∀ x : ForestV φ k, (∀ p s, x ≠ .inl (.inl (v₀, p, s))) → μ'.val x = μ.val x := by
      intro x hx
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact blockingMove_apply_other μ _ _ (hx _ _) (hx _ _) (by rw [hv₀]; exact hx _ _) (by rw [hv₀]; exact hx _ _)
    refine ⟨Function.update α v₀ (!pol₀), ?_, ?_⟩
    · intro v
      by_cases hvv : v = v₀
      · subst hvv; right; simp only [Function.update_self, Bool.not_not]
        intro s
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hs : s = s₀
          · subst hs; exact blockingMove_apply_left μ _ _
          · have hs' : s = !s₀ := by cases s <;> cases s₀ <;> first | rfl | exact absurd rfl hs
            subst hs'; rw [Bool.not_not]; exact blockingMove_apply_right μ _ _
        · by_cases hs : s = s₀
          · subst hs; exact blockingMove_apply_right μ _ _
          · have hs' : s = !s₀ := by cases s <;> cases s₀ <;> first | rfl | exact absurd rfl hs
            subst hs'; rw [Bool.not_not]; exact blockingMove_apply_left μ _ _
      · rcases hvar v with hvi | hvl
        · left; intro p s; rw [htouch _ (by intro _ _ h; cases h; exact hvv rfl)]; exact hvi p s
        · right; rw [Function.update_of_ne hvv]; exact varLocked_step φ hk hvl hb
    · intro c
      rcases hcl c with hci | ⟨idx, hsat, hni⟩
      · left; intro t; rw [htouch _ (by intro _ _ h; cases h)]; exact hci t
      · right; refine ⟨idx, ?_, ?_⟩
        · have hne : (φ.clauses[c] idx).1 ≠ v₀ := fun h => hni (h ▸ hv₀)
          rw [Function.update_of_ne hne]; exact hsat
        · have hne : (φ.clauses[c] idx).1 ≠ v₀ := fun h => hni (h ▸ hv₀)
          intro hi'; exact hni (fun p s => by rw [← htouch _ (by intro _ _ h; cases h; exact hne rfl)]; exact hi' p s)
  · push_neg at hcaseA
    refine ⟨α, ?_, ?_⟩
    · intro v
      rcases hvar v with hvi | hvl
      · left; intro p s
        have h1 : Sum.inl (Sum.inl (v, p, s)) ≠ i := Ne.symm (hcaseA v p s hvi).1
        have h2 : Sum.inl (Sum.inl (v, p, s)) ≠ j := Ne.symm (hcaseA v p s hvi).2
        have h3 : Sum.inl (Sum.inl (v, p, s)) ≠ μ.val i := fun h =>
          (hcaseA v (!p) (!s) hvi).1 (by rw [← μ.2 i, ← h, hvi])
        have h4 : Sum.inl (Sum.inl (v, p, s)) ≠ μ.val j := fun h =>
          (hcaseA v (!p) (!s) hvi).2 (by rw [← μ.2 j, ← h, hvi])
        rw [blockingMove_apply_other μ _ _ h1 h2 h3 h4]; exact hvi p s
      · right; exact varLocked_step φ hk hvl hb
    · intro c
      rcases hcl c with hci | ⟨idx, hsat, hni⟩
      · by_cases hcl' : ClInit φ μ' c
        · left; exact hcl'
        · right
          have hhit : ∃ isY idx, i = .inl (.inr (c, isY, idx)) ∨ j = .inl (.inr (c, isY, idx)) := by
            by_contra hno; push_neg at hno
            apply hcl'; intro t
            have h1 : Sum.inl (Sum.inr (c, false, t)) ≠ i := Ne.symm (hno false t).1
            have h2 : Sum.inl (Sum.inr (c, false, t)) ≠ j := Ne.symm (hno false t).2
            have h3 : Sum.inl (Sum.inr (c, false, t)) ≠ μ.val i := fun h =>
              (hno true t).1 (by rw [← μ.2 i, ← h, hci])
            have h4 : Sum.inl (Sum.inr (c, false, t)) ≠ μ.val j := fun h =>
              (hno true t).2 (by rw [← μ.2 j, ← h, hci])
            rw [blockingMove_apply_other μ _ _ h1 h2 h3 h4]; exact hci t
          rcases hhit with ⟨isY, idx, rfl | rfl⟩
          · obtain ⟨rfl, rfl⟩ := clInit_broken_witness φ hk hp hci hb
            set v := (φ.clauses[c] idx).1; set pol := (φ.clauses[c] idx).2
            have hni : ¬ VarInit φ μ v := fun hvi => (hcaseA v pol false hvi).2 rfl
            have hvl : VarLocked φ μ v (!α v) := (hvar v).resolve_left hni
            have hpol : α v = pol := by
              by_contra hne
              have heq : pol = !α v := by cases h1 : α v <;> cases h2 : pol <;> first | rfl | exact absurd (h1.trans h2.symm) hne
              have hrank : (forestProfile φ hk).rank (.inl (.inl (v, pol, false)))
                  (μ.val (.inl (.inl (v, pol, false)))) = 1 := by
                rw [heq, hvl false]; exact rank_var_mate φ hk v (!α v) false
              exact (not_endpoint_of_rank_one φ hk hb hrank).2 rfl
            exact ⟨idx, hpol, (varLocked_step φ hk hvl hb).not_varInit φ⟩
          · obtain ⟨rfl, rfl⟩ := clInit_broken_witness φ hk hp hci (isKBlockingPair_symm φ hk hb)
            set v := (φ.clauses[c] idx).1; set pol := (φ.clauses[c] idx).2
            have hni : ¬ VarInit φ μ v := fun hvi => (hcaseA v pol false hvi).1 rfl
            have hvl : VarLocked φ μ v (!α v) := (hvar v).resolve_left hni
            have hpol : α v = pol := by
              by_contra hne
              have heq : pol = !α v := by cases h1 : α v <;> cases h2 : pol <;> first | rfl | exact absurd (h1.trans h2.symm) hne
              have hrank : (forestProfile φ hk).rank (.inl (.inl (v, pol, false)))
                  (μ.val (.inl (.inl (v, pol, false)))) = 1 := by
                rw [heq, hvl false]; exact rank_var_mate φ hk v (!α v) false
              exact (not_endpoint_of_rank_one φ hk hb hrank).1 rfl
            exact ⟨idx, hpol, (varLocked_step φ hk hvl hb).not_varInit φ⟩
      · right
        have hvl : VarLocked φ μ (φ.clauses[c] idx).1 (!α (φ.clauses[c] idx).1) :=
          (hvar _).resolve_left hni
        exact ⟨idx, hsat, (varLocked_step φ hk hvl hb).not_varInit φ⟩

theorem forest_sound
    (hreach : KReachable (forestGraph φ hk) (forestProfile φ hk).rank k
      (forestStart φ k) (forestTarget φ k)) : φ.Satisfiable := by
  have hinv : SoundInv φ (forestTarget φ k) := by
    have hgen : ∀ μ, KReachable (forestGraph φ hk) (forestProfile φ hk).rank k
        (forestStart φ k) μ → SoundInv φ μ := by
      intro μ hr
      induction hr with
      | refl => exact soundInv_start φ
      | tail _ hstep ih => exact soundInv_step φ hk ih hstep
    exact hgen _ hreach
  rcases hinv with ⟨_, α, _, hcl⟩
  refine ⟨α, fun c => ?_⟩
  rcases hcl c with hci | ⟨j, hsat, _⟩
  · exfalso
    have h0 := hci ⟨0, by decide⟩
    simp [forestTargetFun, next3] at h0
  · exact ⟨j, hsat⟩

end Soundness

section Completeness

variable (φ : Formula) {k : ℕ} (hk : 2 ≤ k)

private theorem blockingMove_apply_abandoned_left {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j : α} (hij : i ≠ j) (hne : μ.val i ≠ j) (hi : μ.val i ≠ i) :
    (blockingMove μ hij hne).val (μ.val i) = μ.val i := by
  simp [blockingMove, blockingMoveFun, hi, hne]

private theorem blockingMove_apply_abandoned_right {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j : α} (hij : i ≠ j) (hne : μ.val i ≠ j) (hj : μ.val j ≠ j) :
    (blockingMove μ hij hne).val (μ.val j) = μ.val j := by
  have h1 : μ.val j ≠ i := fun h => hne (by rw [← h, μ.2])
  simp [blockingMove, blockingMoveFun, h1, hj]

/-- Phase 1 invariant: variables in `S` have false literal locked and true literal single. -/
private def Phase1Spec (α : Fin φ.numVars → Bool) (S : Finset (Fin φ.numVars))
    (μ : Matching (ForestV φ k)) : Prop :=
  PadsFrozen φ μ ∧
  (∀ c, ClInit φ μ c) ∧
  (∀ v, v ∉ S → VarInit φ μ v) ∧
  (∀ v, v ∈ S →
    VarLocked φ μ v (!α v) ∧
    μ.val (.inl (.inl (v, α v, false))) = .inl (.inl (v, α v, false)) ∧
    μ.val (.inl (.inl (v, α v, true))) = .inl (.inl (v, α v, true)))

private theorem phase1_reach (α : Fin φ.numVars → Bool) (S : Finset (Fin φ.numVars)) :
    ∃ μ, KReachable (forestGraph φ hk) (forestProfile φ hk).rank k (forestStart φ k) μ ∧
      IsAcceptable (forestGraph φ hk) μ ∧ Phase1Spec φ α S μ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨forestStart φ k, .refl, forestStart_isAcceptable φ hk, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert v₀ S hv₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hcl, hout, hin⟩
    have hvinit : VarInit φ μ v₀ := hout v₀ hv₀
    let a : ForestV φ k := .inl (.inl (v₀, !α v₀, false))
    let b : ForestV φ k := .inl (.inl (v₀, !α v₀, true))
    have hadj : (forestGraph φ hk).Adj a b := by simp [forestGraph, forestList, a, b]
    have hneq : μ.val a ≠ b := by
      dsimp only [a, b]; rw [hvinit]; intro h
      have := congrArg (fun x => match x with | .inl (.inl (_, p, _)) => p | _ => false) h
      cases hα : α v₀ <;> simp [hα] at this
    have hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ a b := by
      refine ⟨hadj, hneq, ?_, ?_⟩
      · dsimp only [a, b]
        rw [hvinit (!α v₀) false, rank_var_opp φ hk v₀ (!α v₀) false]
        have hr := rank_var_mate φ hk v₀ (!α v₀) false
        rw [Bool.not_false] at hr; omega
      · dsimp only [a, b]
        rw [hvinit (!α v₀) true, rank_var_opp φ hk v₀ (!α v₀) true]
        have hr := rank_var_mate φ hk v₀ (!α v₀) true
        rw [Bool.not_true] at hr; omega
    let μ' := blockingMove μ ((forestGraph φ hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ μ' :=
      ⟨hacc, a, b, hb, rfl⟩
    have htouch : ∀ x : ForestV φ k, (∀ p s, x ≠ .inl (.inl (v₀, p, s))) → μ'.val x = μ.val x := by
      intro x hx
      exact blockingMove_apply_other μ _ _ (hx _ _) (hx _ _)
        (by rw [hvinit]; exact hx _ _) (by rw [hvinit]; exact hx _ _)
    refine ⟨μ', hreach.tail hstep, hstep.isAcceptable_right,
      padsFrozen_step φ hk hp hb,
      fun c j => by rw [htouch _ (by intro _ _ h; cases h)]; exact hcl c j,
      fun v hv => by
        have hne : v ≠ v₀ := fun h => hv (h ▸ Finset.mem_insert_self v₀ S)
        have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
        intro p s; rw [htouch _ (by intro _ _ h; cases h; exact hne rfl)]; exact hout v hvS p s,
      fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · refine ⟨fun s => ?_, ?_, ?_⟩
      · cases s
        · exact blockingMove_apply_left μ _ _
        · exact blockingMove_apply_right μ _ _
      · have hma : μ.val b = .inl (.inl (v, α v, false)) := by
          simpa [b] using hvinit (!α v) true
        rw [← hma]
        exact blockingMove_apply_abandoned_right μ _ _ (by
          rw [hma]; dsimp only [b]; intro h
          have := congrArg (fun x => match x with | .inl (.inl (_, p, _)) => p | _ => false) h
          cases hα : α v <;> simp [hα] at this)
      · have hmb : μ.val a = .inl (.inl (v, α v, true)) := by
          simpa [a] using hvinit (!α v) false
        rw [← hmb]
        exact blockingMove_apply_abandoned_left μ _ _ (by
          rw [hmb]; dsimp only [a]; intro h
          have := congrArg (fun x => match x with | .inl (.inl (_, p, _)) => p | _ => false) h
          cases hα : α v <;> simp [hα] at this)
    · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hvS)
      rcases hin v hvS with ⟨hvl, hsf, hst⟩
      refine ⟨varLocked_step φ hk hvl hb, ?_, ?_⟩
      · rw [htouch _ (by intro _ _ h; cases h; exact hne rfl)]; exact hsf
      · rw [htouch _ (by intro _ _ h; cases h; exact hne rfl)]; exact hst

private theorem pairwise_idxOfDec_lt {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → l.Pairwise (fun x y => idxOfDec x l < idxOfDec y l)
  | [], _ => .nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
      simp [idxOfDec, hxy]
    · exact (pairwise_idxOfDec_lt hnd.2).imp_of_mem fun {a b} ha hb hlt => by
        have hxa : x ≠ a := fun h => hnd.1 (h ▸ ha)
        have hxb : x ≠ b := fun h => hnd.1 (h ▸ hb)
        simp only [idxOfDec, if_neg hxa, if_neg hxb]; omega

private def ClHalfFree (μ : Matching (ForestV φ k)) (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (.inl (.inr (c, false, j))) = .inl (.inr (c, false, j)) ∧
  μ.val (.inl (.inr (c, true, j))) = .inl (.inr (c, true, j)) ∧
  (∀ t : Fin 3, t ≠ j → μ.val (.inl (.inr (c, false, t))) = .inl (.inr (c, true, t)))

/-- Visit a list `l` of winning occurrences of `(v, pol)` in decreasing `idxOfDec` order, then
lock `(v, pol, false) ↔ (v, pol, true)`, releasing each visited clause into `ClHalfFree`. -/
private theorem visitList_reach (v : Fin φ.numVars) (pol : Bool)
    (l : List (Fin φ.clauses.length × Fin 3))
    (hl_mem : ∀ o ∈ l, φ.clauses[o.1] o.2 = (v, pol))
    (hl_dec : l.Pairwise (fun o₁ o₂ => idxOfDec o₂ (litOccs φ v pol) < idxOfDec o₁ (litOccs φ v pol)))
    (hl_c : l.Pairwise (fun o₁ o₂ => o₁.1 ≠ o₂.1))
    (cur : Option (Fin φ.clauses.length × Fin 3))
    (hcur : ∀ o₀, cur = some o₀ →
      φ.clauses[o₀.1] o₀.2 = (v, pol) ∧
      (∀ o ∈ l, idxOfDec o (litOccs φ v pol) < idxOfDec o₀ (litOccs φ v pol)) ∧
      (∀ o ∈ l, o.1 ≠ o₀.1))
    (μ : Matching (ForestV φ k)) (hacc : IsAcceptable (forestGraph φ hk) μ)
    (hvf : match cur with
      | none => μ.val (.inl (.inl (v, pol, false))) = Sum.inl (Sum.inl (v, pol, false))
      | some o₀ => μ.val (.inl (.inl (v, pol, false))) = Sum.inl (Sum.inr (o₀.1, false, o₀.2)))
    (hvt : μ.val (.inl (.inl (v, pol, true))) = .inl (.inl (v, pol, true)))
    (hcl : ∀ o ∈ l, ClInit φ μ o.1) :
    ∃ μ', KReachable (forestGraph φ hk) (forestProfile φ hk).rank k μ μ' ∧
      IsAcceptable (forestGraph φ hk) μ' ∧
      VarLocked φ μ' v pol ∧
      (∀ o₀, cur = some o₀ → μ'.val (.inl (.inr (o₀.1, false, o₀.2))) = .inl (.inr (o₀.1, false, o₀.2))) ∧
      (∀ o ∈ l, ClHalfFree φ μ' o.1 o.2) ∧
      (∀ x : ForestV φ k,
        x ≠ .inl (.inl (v, pol, false)) → x ≠ .inl (.inl (v, pol, true)) →
        (∀ o₀, cur = some o₀ → x ≠ .inl (.inr (o₀.1, false, o₀.2))) →
        (∀ o ∈ l, ∀ isY t, x ≠ .inl (.inr (o.1, isY, t))) →
        μ'.val x = μ.val x) := by
  induction l generalizing cur μ with
  | nil =>
    let a : ForestV φ k := .inl (.inl (v, pol, false))
    let b : ForestV φ k := .inl (.inl (v, pol, true))
    have hadj : (forestGraph φ hk).Adj a b := by simp [forestGraph, forestList, a, b]
    have hneq : μ.val a ≠ b := by
      cases cur with
      | none => rw [hvf]; simp [b]
      | some o₀ => rw [hvf]; simp [b]
    have hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ a b := by
      refine ⟨hadj, hneq, ?_, ?_⟩
      · have hr : (forestProfile φ hk).rank a b = 1 := by
          simpa [a, b] using rank_var_mate φ hk v pol false
        rw [hr]
        cases cur with
        | none => rw [hvf, rank_self_var_false φ hk v pol]; have : 1 ≤ (litOccs φ v pol).length + 1 := by omega
                  have : k ≤ ((litOccs φ v pol).length + 1) * k := Nat.le_mul_of_pos_left k this
                  omega
        | some o₀ =>
          have hlit := (hcur o₀ rfl).1
          rw [hvf, rank_var_clX φ hk hlit, Prod.mk.eta]
          have : 1 ≤ idxOfDec o₀ (litOccs φ v pol) + 1 := by omega
          have : k ≤ (idxOfDec o₀ (litOccs φ v pol) + 1) * k := Nat.le_mul_of_pos_left k this
          omega
      · have hr : (forestProfile φ hk).rank b a = 1 := by
          simpa [a, b] using rank_var_mate φ hk v pol true
        rw [hr, hvt, rank_self_var_true φ hk v pol]; omega
    let μ' := blockingMove μ ((forestGraph φ hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ μ' := ⟨hacc, a, b, hb, rfl⟩
    refine ⟨μ', .single hstep, hstep.isAcceptable_right, ?_, ?_, fun _ h => by simp at h, ?_⟩
    · intro s; cases s
      · exact blockingMove_apply_left μ _ _
      · exact blockingMove_apply_right μ _ _
    · intro o₀ hc0; subst hc0
      rw [← hvf]
      exact blockingMove_apply_abandoned_left μ _ _ (by rw [hvf]; simp [a])
    · intro x hxa hxb hxo _
      have hma : x ≠ μ.val a := by
        cases cur with
        | none => rw [hvf]; exact hxa
        | some o₀ => rw [hvf]; exact hxo o₀ rfl
      have hmb : x ≠ μ.val b := by rw [hvt]; exact hxb
      exact blockingMove_apply_other μ _ _ hxa hxb hma hmb
  | cons o rest ih =>
    have hlit : φ.clauses[o.1] o.2 = (v, pol) := hl_mem o List.mem_cons_self
    have ho_mem : o ∈ litOccs φ v pol := (mem_litOccs φ v pol o).2 hlit
    rw [List.pairwise_cons] at hl_dec hl_c
    let a : ForestV φ k := .inl (.inl (v, pol, false))
    let cx : ForestV φ k := .inl (.inr (o.1, false, o.2))
    have hadj : (forestGraph φ hk).Adj a cx := by
      have h1 : a ∈ forestList φ k cx := by simp [forestList, a, cx, hlit]
      exact forestList_mem_symm φ k h1
    have hneq : μ.val a ≠ cx := by
      cases cur with
      | none => rw [hvf]; simp [cx]
      | some o₀ =>
        rw [hvf]; intro h
        simp only [cx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        exact (hcur o₀ rfl).2.2 o List.mem_cons_self h.1.symm
    have hb : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ a cx := by
      refine ⟨hadj, hneq, ?_, ?_⟩
      · change (forestProfile φ hk).rank (.inl (.inl (v, pol, false))) (.inl (.inr (o.1, false, o.2))) + k ≤ _
        rw [rank_var_clX φ hk hlit, Prod.mk.eta]
        cases cur with
        | none =>
          rw [hvf, rank_self_var_false φ hk v pol]
          have hlt := idxOfDec_lt_length_of_mem ho_mem
          have hmul : (idxOfDec o (litOccs φ v pol) + 2) * k ≤ ((litOccs φ v pol).length + 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          have h1 : (idxOfDec o (litOccs φ v pol) + 2) * k = (idxOfDec o (litOccs φ v pol) + 1) * k + k := by
            rw [show idxOfDec o (litOccs φ v pol) + 2 = (idxOfDec o (litOccs φ v pol) + 1) + 1 by omega,
              Nat.add_mul, Nat.one_mul]
          omega
        | some o₀ =>
          have h0 := hcur o₀ rfl
          rw [hvf, rank_var_clX φ hk h0.1, Prod.mk.eta]
          have hlt := h0.2.1 o List.mem_cons_self
          have hmul : (idxOfDec o (litOccs φ v pol) + 2) * k ≤ (idxOfDec o₀ (litOccs φ v pol) + 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          have h1 : (idxOfDec o (litOccs φ v pol) + 2) * k = (idxOfDec o (litOccs φ v pol) + 1) * k + k := by
            rw [show idxOfDec o (litOccs φ v pol) + 2 = (idxOfDec o (litOccs φ v pol) + 1) + 1 by omega,
              Nat.add_mul, Nat.one_mul]
          omega
      · have hcx : μ.val cx = .inl (.inr (o.1, true, o.2)) := hcl o List.mem_cons_self o.2
        have hr1 : (forestProfile φ hk).rank cx a = 1 := by
          have := rank_clX_lit φ hk o.1 o.2; simpa [cx, a, hlit] using this
        rw [hr1, hcx, rank_clX_sameY φ hk o.1 o.2]; omega
    let μ₁ := blockingMove μ ((forestGraph φ hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ μ₁ := ⟨hacc, a, cx, hb, rfl⟩
    have h1_other : ∀ x : ForestV φ k, x ≠ a → x ≠ cx →
        (∀ o₀, cur = some o₀ → x ≠ .inl (.inr (o₀.1, false, o₀.2))) →
        x ≠ .inl (.inr (o.1, true, o.2)) → μ₁.val x = μ.val x := by
      intro x hxa hxcx hxo hxy
      have hma : x ≠ μ.val a := by
        cases cur with
        | none => rw [hvf]; exact hxa
        | some o₀ => rw [hvf]; exact hxo o₀ rfl
      have hmcx : x ≠ μ.val cx := by rw [hcl o List.mem_cons_self o.2]; exact hxy
      exact blockingMove_apply_other μ _ _ hxa hxcx hma hmcx
    have hcur1 : ∀ o₀, some o = some o₀ →
        φ.clauses[o₀.1] o₀.2 = (v, pol) ∧
        (∀ o' ∈ rest, idxOfDec o' (litOccs φ v pol) < idxOfDec o₀ (litOccs φ v pol)) ∧
        (∀ o' ∈ rest, o'.1 ≠ o₀.1) := by
      intro o₀ ho₀; cases ho₀; exact ⟨hlit, hl_dec.1, fun o' ho' => (hl_c.1 o' ho').symm⟩
    have hvt1 : μ₁.val (.inl (.inl (v, pol, true))) = .inl (.inl (v, pol, true)) := by
      rw [h1_other _ (by simp [a]) (by simp [cx]) (fun _ _ => by simp) (by simp)]
      exact hvt
    have hcl1 : ∀ o' ∈ rest, ClInit φ μ₁ o'.1 := by
      intro o' ho' t
      have hne1 : o'.1 ≠ o.1 := (hl_c.1 o' ho').symm
      rw [h1_other _ (by simp [a])
        (by intro h; simp only [cx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact hne1 h.1)
        (fun o₀ hc0 h => by
          simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
          exact (hcur o₀ hc0).2.2 o' (List.mem_cons_of_mem _ ho') h.1)
        (by simp)]
      exact hcl o' (List.mem_cons_of_mem _ ho') t
    obtain ⟨μ', hreach', hacc', hlock', hrel', hhalf', hframe'⟩ :=
      ih (fun o' ho' => hl_mem o' (List.mem_cons_of_mem _ ho')) hl_dec.2 hl_c.2
        (some o) hcur1 μ₁ hstep.isAcceptable_right (blockingMove_apply_left μ _ _) hvt1 hcl1
    refine ⟨μ', (Relation.ReflTransGen.single hstep).trans hreach', hacc', hlock', ?_, ?_, ?_⟩
    · intro o₀ hc0
      have hne0 : o.1 ≠ o₀.1 := (hcur o₀ hc0).2.2 o List.mem_cons_self
      rw [hframe' _ (by simp) (by simp)
        (fun o₁ ho₁ h => by
          cases ho₁; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
          exact hne0 h.1.symm)
        (fun o' ho' _ _ h => by
          simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
          exact (hcur o₀ hc0).2.2 o' (List.mem_cons_of_mem _ ho') h.1.symm)]
      subst hc0; rw [← hvf]
      exact blockingMove_apply_abandoned_left μ _ _ (by rw [hvf]; simp [a])
    · intro o' ho'
      rcases List.mem_cons.mp ho' with ho_eq | hrest
      · rw [ho_eq]; refine ⟨hrel' o rfl, ?_, ?_⟩
        · rw [hframe' _ (by simp) (by simp)
            (fun o₁ ho₁ => by cases ho₁; simp)
            (fun o₂ ho₂ _ _ h => by
              simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              exact hl_c.1 o₂ ho₂ h.1)]
          have hmcx : μ.val cx = .inl (.inr (o.1, true, o.2)) := hcl o List.mem_cons_self o.2
          rw [← hmcx]
          exact blockingMove_apply_abandoned_right μ _ _ (by rw [hmcx]; simp [cx])
        · intro t ht
          rw [hframe' _ (by simp) (by simp)
            (fun o₁ ho₁ h => by
              cases ho₁; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ht h.2.2)
            (fun o₂ ho₂ _ _ h => by
              simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              exact hl_c.1 o₂ ho₂ h.1)]
          rw [h1_other _ (by simp [a])
            (by intro h; simp only [cx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact ht h.2.2)
            (fun o₀ hc0 h => by
              simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              exact (hcur o₀ hc0).2.2 o List.mem_cons_self h.1)
            (by simp)]
          exact hcl o List.mem_cons_self t
      · exact hhalf' o' hrest
    · intro x hxa hxb hxo hxcl
      rw [hframe' x hxa hxb
        (fun o₁ ho₁ => by cases ho₁; exact hxcl o List.mem_cons_self false o.2)
        (fun o' ho' isY t => hxcl o' (List.mem_cons_of_mem _ ho') isY t)]
      exact h1_other x hxa (hxcl o List.mem_cons_self false o.2) hxo (hxcl o List.mem_cons_self true o.2)
/-- Phase 2 invariant: variables in `S` are fully parallel-matched, and every clause whose
chosen winning literal belongs to `v ∈ S` is in `ClHalfFree`. -/
private def Phase2Spec (α : Fin φ.numVars → Bool) (win : Fin φ.clauses.length → Fin 3)
    (S : Finset (Fin φ.numVars)) (μ : Matching (ForestV φ k)) : Prop :=
  PadsFrozen φ μ ∧
  (∀ v, VarLocked φ μ v (!α v)) ∧
  (∀ v, v ∈ S → VarLocked φ μ v (α v)) ∧
  (∀ v, v ∉ S →
    μ.val (.inl (.inl (v, α v, false))) = .inl (.inl (v, α v, false)) ∧
    μ.val (.inl (.inl (v, α v, true))) = .inl (.inl (v, α v, true))) ∧
  (∀ c, (φ.clauses[c] (win c)).1 ∈ S → ClHalfFree φ μ c (win c)) ∧
  (∀ c, (φ.clauses[c] (win c)).1 ∉ S → ClInit φ μ c)

private theorem phase2_reach (α : Fin φ.numVars → Bool) (win : Fin φ.clauses.length → Fin 3)
    (hwin : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (win c)).1 = (φ.clauses[c] (win c)).2)
    {μ₁ : Matching (ForestV φ k)} (hacc₁ : IsAcceptable (forestGraph φ hk) μ₁)
    (hp₁ : Phase1Spec φ α Finset.univ μ₁) (S : Finset (Fin φ.numVars)) :
    ∃ μ, KReachable (forestGraph φ hk) (forestProfile φ hk).rank k μ₁ μ ∧
      IsAcceptable (forestGraph φ hk) μ ∧ Phase2Spec φ α win S μ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨μ₁, .refl, hacc₁, hp₁.1,
      fun v => (hp₁.2.2.2 v (Finset.mem_univ v)).1,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun v _ => (hp₁.2.2.2 v (Finset.mem_univ v)).2,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun c _ => hp₁.2.1 c⟩
  | @insert v₀ S hv₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hfl, htl, hsing, hhf, hci⟩
    let L : List (Fin φ.clauses.length × Fin 3) :=
      ((litOccs φ v₀ (α v₀)).filter fun o => decide (o.2 = win o.1)).reverse
    have hL_mem : ∀ o ∈ L, φ.clauses[o.1] o.2 = (v₀, α v₀) := by
      intro o ho; simp only [L, List.mem_reverse, List.mem_filter] at ho
      exact (mem_litOccs φ v₀ (α v₀) o).1 ho.1
    have hL_win : ∀ o ∈ L, o.2 = win o.1 := by
      intro o ho; simp only [L, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at ho
      exact ho.2
    have hL_iff : ∀ c : Fin φ.clauses.length, (c, win c) ∈ L ↔ (φ.clauses[c] (win c)).1 = v₀ := by
      intro c
      simp only [L, List.mem_reverse, List.mem_filter, mem_litOccs, decide_eq_true_eq, and_true]
      constructor
      · intro h; exact congrArg Prod.fst h
      · intro h; exact Prod.ext h (by rw [← hwin c, h])
    have hL_dec : L.Pairwise (fun o₁ o₂ => idxOfDec o₂ (litOccs φ v₀ (α v₀)) < idxOfDec o₁ (litOccs φ v₀ (α v₀))) := by
      rw [List.pairwise_reverse]
      exact (pairwise_idxOfDec_lt (nodup_litOccs φ v₀ (α v₀))).filter _
    have hL_c : L.Pairwise (fun o₁ o₂ => o₁.1 ≠ o₂.1) := by
      have hnd : L.Nodup := List.nodup_reverse.2 ((nodup_litOccs φ v₀ (α v₀)).filter _)
      exact hnd.imp_of_mem fun {o₁ o₂} h1 h2 hne heq =>
        hne (Prod.ext heq (by rw [hL_win o₁ h1, hL_win o₂ h2, heq]))
    obtain ⟨μ', hreach', hacc', hlock', _, hhalf', hframe'⟩ :=
      visitList_reach φ hk v₀ (α v₀) L hL_mem hL_dec hL_c none (fun _ h => by cases h)
        μ hacc (hsing v₀ hv₀).1 (hsing v₀ hv₀).2
        (fun o ho => hci o.1 (by
          have h1 : (φ.clauses[o.1] (win o.1)).1 = v₀ := by
            have := hL_mem o ho; rw [hL_win o ho] at this; exact congrArg Prod.fst this
          rw [h1]; exact hv₀))
    refine ⟨μ', hreach.trans hreach', hacc', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pid
      rw [hframe' _ (by simp) (by simp) (fun _ h => by cases h) (fun _ _ _ _ => by simp)]
      exact hp pid
    · intro v s
      rw [hframe' _
        (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, hp', _⟩; cases hα : α v <;> simp [hα] at hp')
        (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, hp', _⟩; cases hα : α v <;> simp [hα] at hp')
        (fun _ h => by cases h) (fun _ _ _ _ => by simp)]
      exact hfl v s
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact hlock'
      · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hvS)
        intro s
        rw [hframe' _ (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne h.1)
          (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne h.1)
          (fun _ h => by cases h) (fun _ _ _ _ => by simp)]
        exact htl v hvS s
    · intro v hv
      have hne : v ≠ v₀ := fun h => hv (h ▸ Finset.mem_insert_self v₀ S)
      have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
      constructor
      · rw [hframe' _ (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne h.1)
          (by simp) (fun _ h => by cases h) (fun _ _ _ _ => by simp)]
        exact (hsing v hvS).1
      · rw [hframe' _ (by simp)
          (by intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne h.1)
          (fun _ h => by cases h) (fun _ _ _ _ => by simp)]
        exact (hsing v hvS).2
    · intro c hc
      rcases Finset.mem_insert.mp hc with heq | hcS
      · exact hhalf' (c, win c) ((hL_iff c).2 heq)
      · have hne : (φ.clauses[c] (win c)).1 ≠ v₀ := fun h => hv₀ (h ▸ hcS)
        have hnotL : ∀ o ∈ L, o.1 ≠ c := fun o ho h => by
          have := hL_mem o ho; rw [hL_win o ho, h] at this; exact hne (congrArg Prod.fst this)
        have hfr : ∀ isY t, μ'.val (.inl (.inr (c, isY, t))) = μ.val (.inl (.inr (c, isY, t))) :=
          fun isY t => hframe' _ (by simp) (by simp) (fun _ h => by cases h)
            (fun o ho _ _ h => by simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact hnotL o ho h.1.symm)
        rcases hhf c hcS with ⟨hx, hy, hrest⟩
        exact ⟨by rw [hfr]; exact hx, by rw [hfr]; exact hy, fun t ht => by rw [hfr]; exact hrest t ht⟩
    · intro c hc t
      have hne : (φ.clauses[c] (win c)).1 ≠ v₀ := fun h => hc (h ▸ Finset.mem_insert_self v₀ S)
      have hcS : (φ.clauses[c] (win c)).1 ∉ S := fun h => hc (Finset.mem_insert_of_mem h)
      have hnotL : ∀ o ∈ L, o.1 ≠ c := fun o ho h => by
        have := hL_mem o ho; rw [hL_win o ho, h] at this; exact hne (congrArg Prod.fst this)
      rw [hframe' _ (by simp) (by simp) (fun _ h => by cases h)
        (fun o ho _ _ h => by simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact hnotL o ho h.1.symm)]
      exact hci c hcS t

private theorem fin3_tri (j : Fin 3) :
    next3 j ≠ j ∧ prev3 j ≠ j ∧ next3 j ≠ prev3 j ∧
    next3 (next3 j) = prev3 j ∧ next3 (prev3 j) = j ∧
    prev3 (next3 j) = j ∧ prev3 (prev3 j) = next3 j := by
  fin_cases j <;> decide

private theorem fin3_cases (j t : Fin 3) : t = j ∨ t = next3 j ∨ t = prev3 j := by
  fin_cases j <;> fin_cases t <;> decide

private theorem finish_clause_reach {μ : Matching (ForestV φ k)}
    (hacc : IsAcceptable (forestGraph φ hk) μ) {c : Fin φ.clauses.length} {j : Fin 3}
    (hhalf : ClHalfFree φ μ c j) :
    ∃ μ', KReachable (forestGraph φ hk) (forestProfile φ hk).rank k μ μ' ∧
      IsAcceptable (forestGraph φ hk) μ' ∧
      (∀ t : Fin 3, μ'.val (.inl (.inr (c, false, t))) = .inl (.inr (c, true, next3 t))) ∧
      (∀ x : ForestV φ k, (∀ isY t, x ≠ .inl (.inr (c, isY, t))) → μ'.val x = μ.val x) := by
  have ⟨h10, h20, h12, hn1, hn2, hp1, hp2⟩ := fin3_tri j
  rcases hhalf with ⟨hx0, hy0, hrest⟩
  have hx1 : μ.val (.inl (.inr (c, false, next3 j))) = .inl (.inr (c, true, next3 j)) := hrest _ h10
  have hy1 : μ.val (.inl (.inr (c, true, next3 j))) = .inl (.inr (c, false, next3 j)) := by rw [← hx1, μ.2]
  have hx2 : μ.val (.inl (.inr (c, false, prev3 j))) = .inl (.inr (c, true, prev3 j)) := hrest _ h20
  have hy2 : μ.val (.inl (.inr (c, true, prev3 j))) = .inl (.inr (c, false, prev3 j)) := by rw [← hx2, μ.2]
  -- Move 1: (clX c j, clY c (next3 j))
  have hadj1 : (forestGraph φ hk).Adj (.inl (.inr (c, false, j))) (.inl (.inr (c, true, next3 j))) := by
    simp [forestGraph, forestList]
  have hneq1 : μ.val (.inl (.inr (c, false, j))) ≠ .inl (.inr (c, true, next3 j)) := by rw [hx0]; simp
  have hb1 : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ
      (.inl (.inr (c, false, j))) (.inl (.inr (c, true, next3 j))) := by
    refine ⟨hadj1, hneq1, ?_, ?_⟩
    · rw [hx0, rank_clX_nextY φ hk, rank_self_clX φ hk]; omega
    · rw [hy1, rank_clY_sameX φ hk]
      have hr := rank_clY_prevX φ hk c (next3 j); rw [hp1] at hr; omega
  let μ₁ := blockingMove μ ((forestGraph φ hk).ne_of_adj hadj1) hneq1
  have hs1 : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ μ₁ := ⟨hacc, _, _, hb1, rfl⟩
  have h1_x0 : μ₁.val (.inl (.inr (c, false, j))) = .inl (.inr (c, true, next3 j)) := blockingMove_apply_left μ _ _
  have h1_x1 : μ₁.val (.inl (.inr (c, false, next3 j))) = .inl (.inr (c, false, next3 j)) := by
    rw [← hy1]; exact blockingMove_apply_abandoned_right μ _ _ (by rw [hy1]; simp)
  have h1_y0 : μ₁.val (.inl (.inr (c, true, j))) = .inl (.inr (c, true, j)) := by
    rw [blockingMove_apply_other μ _ _ (by simp) (by simp [h10.symm]) (by rw [hx0]; simp) (by rw [hy1]; simp)]; exact hy0
  have h1_y2 : μ₁.val (.inl (.inr (c, true, prev3 j))) = .inl (.inr (c, false, prev3 j)) := by
    rw [blockingMove_apply_other μ _ _ (by simp) (by simp [h12.symm]) (by rw [hx0]; simp) (by rw [hy1]; simp)]; exact hy2
  -- Move 2: (clX c (next3 j), clY c (prev3 j))
  have hadj2 : (forestGraph φ hk).Adj (.inl (.inr (c, false, next3 j))) (.inl (.inr (c, true, prev3 j))) := by
    rw [← hn1]; simp [forestGraph, forestList]
  have hneq2 : μ₁.val (.inl (.inr (c, false, next3 j))) ≠ .inl (.inr (c, true, prev3 j)) := by rw [h1_x1]; simp
  have hb2 : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ₁
      (.inl (.inr (c, false, next3 j))) (.inl (.inr (c, true, prev3 j))) := by
    refine ⟨hadj2, hneq2, ?_, ?_⟩
    · rw [h1_x1, rank_self_clX φ hk]
      have hr := rank_clX_nextY φ hk c (next3 j); rw [hn1] at hr; omega
    · rw [h1_y2, rank_clY_sameX φ hk]
      have hr := rank_clY_prevX φ hk c (prev3 j); rw [hp2] at hr; omega
  let μ₂ := blockingMove μ₁ ((forestGraph φ hk).ne_of_adj hadj2) hneq2
  have hs2 : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ₁ μ₂ := ⟨hs1.isAcceptable_right, _, _, hb2, rfl⟩
  have h2_x0 : μ₂.val (.inl (.inr (c, false, j))) = .inl (.inr (c, true, next3 j)) := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp [h10.symm]) (by simp) (by rw [h1_x1]; simp [h10.symm])
      (by rw [h1_y2]; simp [h20.symm])]; exact h1_x0
  have h2_x1 : μ₂.val (.inl (.inr (c, false, next3 j))) = .inl (.inr (c, true, prev3 j)) := blockingMove_apply_left μ₁ _ _
  have h2_x2 : μ₂.val (.inl (.inr (c, false, prev3 j))) = .inl (.inr (c, false, prev3 j)) := by
    rw [← h1_y2]; exact blockingMove_apply_abandoned_right μ₁ _ _ (by rw [h1_y2]; simp)
  have h2_y0 : μ₂.val (.inl (.inr (c, true, j))) = .inl (.inr (c, true, j)) := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp) (by simp [h20.symm]) (by rw [h1_x1]; simp)
      (by rw [h1_y2]; simp)]; exact h1_y0
  -- Move 3: (clX c (prev3 j), clY c j)
  have hadj3 : (forestGraph φ hk).Adj (.inl (.inr (c, false, prev3 j))) (.inl (.inr (c, true, j))) := by
    conv_rhs => rw [← hn2]
    simp [forestGraph, forestList]
  have hneq3 : μ₂.val (.inl (.inr (c, false, prev3 j))) ≠ .inl (.inr (c, true, j)) := by rw [h2_x2]; simp
  have hb3 : IsKBlockingPair (forestGraph φ hk) (forestProfile φ hk).rank k μ₂
      (.inl (.inr (c, false, prev3 j))) (.inl (.inr (c, true, j))) := by
    refine ⟨hadj3, hneq3, ?_, ?_⟩
    · rw [h2_x2, rank_self_clX φ hk]
      have hr := rank_clX_nextY φ hk c (prev3 j); rw [hn2] at hr; omega
    · rw [h2_y0, rank_self_clY φ hk, rank_clY_prevX φ hk]; omega
  let μ₃ := blockingMove μ₂ ((forestGraph φ hk).ne_of_adj hadj3) hneq3
  have hs3 : KBlockingStep (forestGraph φ hk) (forestProfile φ hk).rank k μ₂ μ₃ := ⟨hs2.isAcceptable_right, _, _, hb3, rfl⟩
  refine ⟨μ₃, ((Relation.ReflTransGen.single hs1).tail hs2).tail hs3, hs3.isAcceptable_right, ?_, ?_⟩
  · intro t
    rcases fin3_cases j t with rfl | rfl | rfl
    · rw [blockingMove_apply_other μ₂ _ _ (by simp [h20.symm]) (by simp) (by rw [h2_x2]; simp [h20.symm])
        (by rw [h2_y0]; simp)]; exact h2_x0
    · rw [hn1, blockingMove_apply_other μ₂ _ _ (by simp [h12]) (by simp) (by rw [h2_x2]; simp [h12])
        (by rw [h2_y0]; simp)]; exact h2_x1
    · rw [hn2]; exact blockingMove_apply_left μ₂ _ _
  · intro x hx
    rw [blockingMove_apply_other μ₂ _ _ (hx false (prev3 j)) (hx true j)
      (by rw [h2_x2]; exact hx false (prev3 j)) (by rw [h2_y0]; exact hx true j)]
    rw [blockingMove_apply_other μ₁ _ _ (hx false (next3 j)) (hx true (prev3 j))
      (by rw [h1_x1]; exact hx false (next3 j)) (by rw [h1_y2]; exact hx false (prev3 j))]
    exact blockingMove_apply_other μ _ _ (hx false j) (hx true (next3 j))
      (by rw [hx0]; exact hx false j) (by rw [hy1]; exact hx false (next3 j))

private def Phase3Spec (win : Fin φ.clauses.length → Fin 3) (T : Finset (Fin φ.clauses.length))
    (μ : Matching (ForestV φ k)) : Prop :=
  PadsFrozen φ μ ∧
  (∀ v pol, VarLocked φ μ v pol) ∧
  (∀ c, c ∈ T → ∀ t : Fin 3, μ.val (.inl (.inr (c, false, t))) = .inl (.inr (c, true, next3 t))) ∧
  (∀ c, c ∉ T → ClHalfFree φ μ c (win c))

private theorem phase3_reach (win : Fin φ.clauses.length → Fin 3)
    {μ₂ : Matching (ForestV φ k)} (hacc₂ : IsAcceptable (forestGraph φ hk) μ₂)
    (hp₂ : Phase3Spec φ win ∅ μ₂) (T : Finset (Fin φ.clauses.length)) :
    ∃ μ, KReachable (forestGraph φ hk) (forestProfile φ hk).rank k μ₂ μ ∧
      IsAcceptable (forestGraph φ hk) μ ∧ Phase3Spec φ win T μ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨μ₂, .refl, hacc₂, hp₂⟩
  | @insert c₀ T hc₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hvl, hdone, hrem⟩
    obtain ⟨μ', hreach', hacc', hc₀_done, hframe⟩ :=
      finish_clause_reach φ hk hacc (hrem c₀ hc₀)
    refine ⟨μ', hreach.trans hreach', hacc',
      fun pid => by rw [hframe _ (fun _ _ => by simp)]; exact hp pid,
      fun v pol s => by rw [hframe _ (fun _ _ => by simp)]; exact hvl v pol s,
      fun c hc => ?_, fun c hc => ?_⟩
    · rcases Finset.mem_insert.mp hc with rfl | hcT
      · exact hc₀_done
      · have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hcT)
        intro t
        rw [hframe _ (fun _ _ h => by simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact hne h.1)]
        exact hdone c hcT t
    · have hne : c ≠ c₀ := fun h => hc (h ▸ Finset.mem_insert_self c₀ T)
      have hcT : c ∉ T := fun h => hc (Finset.mem_insert_of_mem h)
      have hfr : ∀ isY t, μ'.val (.inl (.inr (c, isY, t))) = μ.val (.inl (.inr (c, isY, t))) :=
        fun isY t => hframe _ (fun _ _ h => by simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact hne h.1)
      rcases hrem c hcT with ⟨hx, hy, hr⟩
      exact ⟨by rw [hfr]; exact hx, by rw [hfr]; exact hy, fun t ht => by rw [hfr]; exact hr t ht⟩

theorem forest_complete (hsat : φ.Satisfiable) :
    KReachable (forestGraph φ hk) (forestProfile φ hk).rank k
      (forestStart φ k) (forestTarget φ k) := by
  classical
  rcases hsat with ⟨α, hα⟩
  let win : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hwin : ∀ c : Fin φ.clauses.length,
      α (φ.clauses[c] (win c)).1 = (φ.clauses[c] (win c)).2 :=
    fun c => Classical.choose_spec (hα c)
  obtain ⟨μ₁, hr₁, hacc₁, hp₁⟩ := phase1_reach φ hk α Finset.univ
  obtain ⟨μ₂, hr₂, hacc₂, hp₂⟩ := phase2_reach φ hk α win hwin hacc₁ hp₁ Finset.univ
  have hp3₀ : Phase3Spec φ win ∅ μ₂ := by
    refine ⟨hp₂.1, fun v pol => ?_, fun _ h => absurd h (Finset.notMem_empty _),
      fun c _ => hp₂.2.2.2.2.1 c (Finset.mem_univ _)⟩
    by_cases hp : pol = α v
    · subst hp; exact hp₂.2.2.1 v (Finset.mem_univ v)
    · have hp' : pol = !α v := by cases h1 : pol <;> cases h2 : α v <;> first | rfl | exact absurd (h1.trans h2.symm) hp
      subst hp'; exact hp₂.2.1 v
  obtain ⟨μ₃, hr₃, _, hp, hvl, hdone, _⟩ := phase3_reach φ hk win hacc₂ hp3₀ Finset.univ
  have heq : μ₃ = forestTarget φ k := by
    apply Subtype.ext; ext x
    rcases x with (⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
    · exact hvl v pol s
    · cases isY
      · exact hdone c (Finset.mem_univ c) j
      · have h1 := hdone c (Finset.mem_univ c) (prev3 j)
        rw [next3_prev3] at h1
        change μ₃.val _ = Sum.inl (Sum.inr (c, false, prev3 j))
        rw [← h1, μ₃.2]
    · cases b
      · exact hp pid
      · exact hp.apply_padB φ pid
  rw [← heq]
  exact (hr₁.trans hr₂).trans hr₃

end Completeness

theorem reach_target_forest_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (forestGraph φ hk) (forestProfile φ hk).rank k
      (forestStart φ k) (forestTarget φ k) ↔ φ.Satisfiable :=
  ⟨forest_sound φ hk, forest_complete φ hk⟩

end Roommates.Convergence.ReachTargetForest
