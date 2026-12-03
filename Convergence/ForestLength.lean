import Convergence.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Exact convergence length on forests and paths (Theorem 2)

Fanelli and Moscardelli (ECAI 2025, Theorems 4–5) give an upper bound of `|N|^3 / 8` moves and an
example with a number of moves of order `|N|^2` for acyclic graphs. This file proves:
* **Upper bound**: For every finite forest `T = (A ⊔ B, E)` on `n` vertices, every preference map
  `rank : α → α → ℕ`, and every `k ≥ 1`, every `k`-dynamics has length at most `|A| * |B| ≤ ⌊n^2 / 4⌋`.
* **Exact tightness**: For every `n ≥ 1`, the path `P_n` admits a strict profile and a `1`-dynamics
  starting from `emptyMatching` of length **exactly** `⌊n^2 / 4⌋`.

Imports all core convergence definitions directly from `Convergence.Defs`.
-/

namespace Roommates.Convergence.ForestLength

/-! ### Part 2: Exact tightness on the path `P_n` (`⌊n^2 / 4⌋` steps from `emptyMatching`) -/

section PathTightness

/-- The path graph `P_n` on `Fin n`: `i` and `j` are adjacent iff `|i - j| = 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm _ _ h := h.symm
  loopless _ h := by rcases h with h | h <;> omega

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j => by
  unfold pathGraph; infer_instance

/-- Strictly right-preferring ranks on `P_n`: each vertex prefers `i + 1` (rank 1) over `i - 1`
(rank 2 if `i + 1 < n`, else rank 1); single has rank `deg(i) + 1`. -/
def pathRank (n : ℕ) (i j : Fin n) : ℕ :=
  if j.val = i.val + 1 then 1
  else if i.val = j.val + 1 then (if i.val + 1 < n then 2 else 1)
  else (if i.val + 1 < n then 1 else 0) + (if 0 < i.val then 1 else 0) + 1

/-- The strict right-preferring profile on `P_n`. -/
def pathProfile (n : ℕ) : GraphProfile (pathGraph n) :=
  GraphProfile.ofSurj (G := pathGraph n) (pathRank n)
    (fun i => by unfold pathRank; split_ifs <;> omega)
    (fun i j h => by
      rcases h with h | h <;> unfold pathRank <;> split_ifs <;> omega)
    (fun i j h => by
      rcases h with h | h <;> unfold pathRank <;> split_ifs <;> omega)
    (fun i j j' hj hj' heq => by
      rcases hj with hj | hj <;> rcases hj' with hj' | hj'
      · exact Fin.ext (by omega)
      · unfold pathRank at heq; split_ifs at heq <;> omega
      · unfold pathRank at heq; split_ifs at heq <;> omega
      · exact Fin.ext (by omega))
    (fun i r hr1 hr2 => by
      have hself : pathRank n i i =
          (if i.val + 1 < n then 1 else 0) + (if 0 < i.val then 1 else 0) + 1 := by
        unfold pathRank; split_ifs <;> omega
      rw [hself] at hr2
      by_cases hhi : i.val + 1 < n
      · by_cases hlo : 0 < i.val
        · have hr12 : r = 1 ∨ r = 2 := by
            simp only [if_pos hhi, if_pos hlo] at hr2; omega
          rcases hr12 with rfl | rfl
          · refine ⟨⟨i.val + 1, hhi⟩, Or.inl rfl, ?_⟩
            unfold pathRank; simp
          · refine ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
            unfold pathRank; dsimp; split_ifs <;> omega
        · have hr1' : r = 1 := by simp only [if_pos hhi, if_neg hlo] at hr2; omega
          subst hr1'
          refine ⟨⟨i.val + 1, hhi⟩, Or.inl rfl, ?_⟩
          unfold pathRank; simp
      · by_cases hlo : 0 < i.val
        · have hr1' : r = 1 := by simp only [if_neg hhi, if_pos hlo] at hr2; omega
          subst hr1'
          refine ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
          unfold pathRank; dsimp; split_ifs <;> omega
        · simp only [if_neg hhi, if_neg hlo] at hr2; omega)

/-- Matching `M(s, t)` on `P_n` where:
- all vertices `< s` are single EXCEPT (if `0 < t` and `t ≤ s`) the single active edge `{t - 1, t}`;
- all vertices `≥ s` (with `n - s` even) are frozen in adjacent pairs `{s, s+1}, {s+2, s+3}, ...`.
Using `waveMatch n s pos` (for `0 ≤ pos ≤ s`, `s ≤ n`, `Even (n - s)`):
when `pos = 0`, all `< s` are single; when `0 < pos < s`, `{pos - 1, pos}` is matched! -/
private def waveFun (n s pos : ℕ) (x : Fin n) : Fin n :=
  if h1 : pos > 0 ∧ x.val = pos - 1 ∧ pos < n then ⟨pos, h1.2.2⟩
  else if h2 : pos > 0 ∧ x.val = pos then ⟨pos - 1, by omega⟩
  else if h3 : s ≤ x.val ∧ (x.val - s) % 2 = 0 ∧ x.val + 1 < n then ⟨x.val + 1, h3.2.2⟩
  else if h4 : s < x.val ∧ (x.val - s) % 2 = 1 then ⟨x.val - 1, by omega⟩
  else x

private theorem waveFun_val (n s pos : ℕ) (x : Fin n) :
    (waveFun n s pos x).val =
      if pos > 0 ∧ x.val = pos - 1 ∧ pos < n then pos
      else if pos > 0 ∧ x.val = pos then pos - 1
      else if s ≤ x.val ∧ (x.val - s) % 2 = 0 ∧ x.val + 1 < n then x.val + 1
      else if s < x.val ∧ (x.val - s) % 2 = 1 then x.val - 1
      else x.val := by
  unfold waveFun; split_ifs <;> rfl

private theorem waveFun_involutive (n s pos : ℕ) (hpos : pos < s ∨ pos = 0)
    (hs : s ≤ n) (_heven : (n - s) % 2 = 0) :
    Function.Involutive (waveFun n s pos) := by
  intro x
  have hx := x.isLt
  apply Fin.ext
  have h1 : (waveFun n s pos (waveFun n s pos x)).val = _ := waveFun_val n s pos (waveFun n s pos x)
  have h0 : (waveFun n s pos x).val = _ := waveFun_val n s pos x
  by_cases c1 : pos > 0 ∧ x.val = pos - 1 ∧ pos < n
  · have hv : (waveFun n s pos x).val = pos := by rw [h0, if_pos c1]
    rw [h1, hv]; split_ifs <;> omega
  by_cases c2 : pos > 0 ∧ x.val = pos
  · have hv : (waveFun n s pos x).val = pos - 1 := by rw [h0, if_neg c1, if_pos c2]
    rw [h1, hv]; split_ifs <;> omega
  by_cases c3 : s ≤ x.val ∧ (x.val - s) % 2 = 0 ∧ x.val + 1 < n
  · have hv : (waveFun n s pos x).val = x.val + 1 := by rw [h0, if_neg c1, if_neg c2, if_pos c3]
    rw [h1, hv]; split_ifs <;> omega
  by_cases c4 : s < x.val ∧ (x.val - s) % 2 = 1
  · have hv : (waveFun n s pos x).val = x.val - 1 := by
      rw [h0, if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    rw [h1, hv]; split_ifs <;> omega
  · have hv : (waveFun n s pos x).val = x.val := by
      rw [h0, if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    rw [h1, hv, if_neg c1, if_neg c2, if_neg c3, if_neg c4]

private def waveMatch (n s pos : ℕ) (hpos : pos < s ∨ pos = 0)
    (hs : s ≤ n) (heven : (n - s) % 2 = 0) : Matching (Fin n) :=
  ⟨(waveFun_involutive n s pos hpos hs heven).toPerm _, waveFun_involutive n s pos hpos hs heven⟩

private theorem isAcceptable_waveMatch (n s pos : ℕ) (hpos : pos < s ∨ pos = 0)
    (hs : s ≤ n) (heven : (n - s) % 2 = 0) :
    IsAcceptable (pathGraph n) (waveMatch n s pos hpos hs heven) := by
  intro x
  have hx := x.isLt
  simp only [waveMatch, Function.Involutive.coe_toPerm, waveFun]
  split_ifs with h1 h2 h3 h4
  · right; left; change x.val + 1 = pos; omega
  · right; right; change (pos - 1) + 1 = x.val; omega
  · right; left; rfl
  · right; right; change (x.val - 1) + 1 = x.val; omega
  · left; rfl

private theorem waveMatch_zero_eq_empty (n : ℕ) :
    waveMatch n n 0 (Or.inr rfl) le_rfl (by simp) = emptyMatching (Fin n) := by
  apply Subtype.ext; ext x
  have hx := x.isLt
  show (waveFun n n 0 x).val = x.val
  rw [waveFun_val]
  split_ifs <;> omega

private theorem wave_step_mid (n s pos : ℕ) (hpos : pos + 1 < s) (hs : s ≤ n)
    (heven : (n - s) % 2 = 0) :
    KBlockingStep (pathGraph n) (pathProfile n).rank 1
      (waveMatch n s pos (by omega) hs heven)
      (waveMatch n s (pos + 1) (Or.inl hpos) hs heven) := by
  let i : Fin n := ⟨pos, by omega⟩
  let j : Fin n := ⟨pos + 1, by omega⟩
  have hadj : (pathGraph n).Adj i j := Or.inl rfl
  have hmi : (waveMatch n s pos (by omega) hs heven).val i =
      if h : pos > 0 then ⟨pos - 1, by omega⟩ else i := by
    apply Fin.ext
    change (waveFun n s pos i).val = _
    rw [waveFun_val]
    dsimp only [i]
    split_ifs <;> dsimp <;> omega
  have hmj : (waveMatch n s pos (by omega) hs heven).val j = j := by
    apply Fin.ext
    change (waveFun n s pos j).val = j.val
    rw [waveFun_val]
    dsimp only [j]
    split_ifs <;> omega
  have hneq : (waveMatch n s pos (by omega) hs heven).val i ≠ j := by
    rw [hmi]; intro h; have hv := congrArg Fin.val h; split_ifs at hv <;> dsimp [i, j] at hv <;> omega
  refine ⟨isAcceptable_waveMatch n s pos (by omega) hs heven, i, j, ⟨hadj, hneq, ?_, ?_⟩, ?_⟩
  · change pathRank n i j + 1 ≤ pathRank n i ((waveMatch n s pos (by omega) hs heven).val i)
    rw [hmi]; unfold pathRank; split_ifs <;> dsimp [i, j] at * <;> omega
  · change pathRank n j i + 1 ≤ pathRank n j ((waveMatch n s pos (by omega) hs heven).val j)
    rw [hmj]; unfold pathRank; split_ifs <;> dsimp [i, j] at * <;> omega
  · apply Subtype.ext; ext x
    have hx := x.isLt
    change (waveFun n s (pos + 1) x).val =
      (blockingMoveFun (waveMatch n s pos (by omega) hs heven) i j x).val
    rw [waveFun_val]
    by_cases hxi : x = i
    · subst hxi; simp only [blockingMoveFun, ↓reduceIte, i, j]; split_ifs <;> omega
    by_cases hxj : x = j
    · subst hxj
      have hji : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
      simp only [blockingMoveFun, if_neg hji, ↓reduceIte]
      dsimp only [i, j]; split_ifs <;> omega
    by_cases hxp : x = (waveMatch n s pos (by omega) hs heven).val i
    · have hxv : x.val = pos - 1 ∧ pos > 0 := by
        rw [hmi] at hxp
        split_ifs at hxp with hp
        · exact ⟨congrArg Fin.val hxp, hp⟩
        · exact absurd hxp hxi
      have hbf : blockingMoveFun (waveMatch n s pos (by omega) hs heven) i j x = x := by
        rw [blockingMoveFun, if_neg hxi, if_neg hxj, if_pos (Or.inl hxp)]
      rw [hbf]; split_ifs <;> omega
    · have hbf : blockingMoveFun (waveMatch n s pos (by omega) hs heven) i j x =
          waveFun n s pos x := by
        have hxj' : x ≠ (waveMatch n s pos (by omega) hs heven).val j := by rw [hmj]; exact hxj
        have hnor : ¬ (x = (waveMatch n s pos (by omega) hs heven).val i ∨
            x = (waveMatch n s pos (by omega) hs heven).val j) := by
          rintro (h | h); exact hxp h; exact hxj' h
        rw [blockingMoveFun, if_neg hxi, if_neg hxj, if_neg hnor]; rfl
      rw [hbf, waveFun_val]
      have hxi' : x.val ≠ pos := fun h => hxi (Fin.ext h)
      have hxj' : x.val ≠ pos + 1 := fun h => hxj (Fin.ext h)
      have hxp' : ¬ (pos > 0 ∧ x.val = pos - 1) := by
        rintro ⟨hp, hxv⟩
        apply hxp; rw [hmi, dif_pos hp]; exact Fin.ext hxv
      split_ifs <;> omega

private theorem wave_step_end (n s : ℕ) (hs2 : 2 ≤ s) (hs : s ≤ n) (heven : (n - s) % 2 = 0) :
    waveMatch n s (s - 1) (Or.inl (by omega)) hs heven =
      waveMatch n (s - 2) 0 (Or.inr rfl) (by omega) (by omega) := by
  apply Subtype.ext; ext x
  have hx := x.isLt
  simp only [waveMatch, Function.Involutive.coe_toPerm, waveFun]
  split_ifs <;> dsimp <;> omega

/-- Concatenation of two dynamics sharing an endpoint. -/
private theorem isKDynamics_append {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k h1 h2 : ℕ}
    {σ1 : Fin (h1 + 1) → Matching α} {σ2 : Fin (h2 + 1) → Matching α}
    (hσ1 : IsKDynamics G rank k σ1) (hσ2 : IsKDynamics G rank k σ2)
    (hjoin : σ1 ⟨h1, Nat.lt_succ_self h1⟩ = σ2 ⟨0, Nat.zero_lt_succ h2⟩) :
    ∃ σ : Fin (h1 + h2 + 1) → Matching α,
      IsKDynamics G rank k σ ∧ σ ⟨0, by omega⟩ = σ1 ⟨0, by omega⟩ ∧
        σ ⟨h1 + h2, by omega⟩ = σ2 ⟨h2, by omega⟩ := by
  let σ : Fin (h1 + h2 + 1) → Matching α := fun t =>
    if ht : t.val ≤ h1 then σ1 ⟨t.val, by omega⟩ else σ2 ⟨t.val - h1, by omega⟩
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · show IsAcceptable G (σ ⟨0, by omega⟩)
    simp only [σ, Nat.zero_le, dif_pos]
    exact hσ1.1
  · intro t
    have ht := t.isLt
    by_cases hlt : t.val < h1
    · have h1le : t.castSucc.val ≤ h1 := by simp; omega
      have h2le : t.succ.val ≤ h1 := by simp; omega
      simp only [σ, dif_pos h1le, dif_pos h2le]
      exact hσ1.2 ⟨t.val, hlt⟩
    by_cases heq : t.val = h1
    · have h1le : t.castSucc.val ≤ h1 := by simp; omega
      have h2gt : ¬ t.succ.val ≤ h1 := by simp; omega
      simp only [σ, dif_pos h1le, dif_neg h2gt]
      have ha : σ1 ⟨t.castSucc.val, by omega⟩ = σ2 ⟨0, by omega⟩ := by
        convert hjoin using 2; apply Fin.ext; simp [heq]
      have hb : σ2 ⟨t.succ.val - h1, by omega⟩ = σ2 (⟨0, by omega⟩ : Fin h2).succ := by
        congr 1; apply Fin.ext; simp; omega
      rw [ha, hb]
      exact hσ2.2 ⟨0, by omega⟩
    · have h1gt : ¬ t.castSucc.val ≤ h1 := by simp; omega
      have h2gt : ¬ t.succ.val ≤ h1 := by simp; omega
      simp only [σ, dif_neg h1gt, dif_neg h2gt]
      have hstep := hσ2.2 ⟨t.val - h1, by omega⟩
      convert hstep using 2
      apply Fin.ext; simp; omega
  · simp [σ]
  · simp only [σ]
    by_cases h2z : h2 = 0
    · subst h2z; simp [hjoin]
    · have hng : ¬ h1 + h2 ≤ h1 := by omega
      rw [dif_neg hng]; congr 1; apply Fin.ext; dsimp; omega

/-- One complete wave of `s - 1` steps takes `waveMatch n s 0` to `waveMatch n (s - 2) 0`. -/
private theorem exists_wave_dynamics (n s : ℕ) (hs2 : 2 ≤ s) (hs : s ≤ n)
    (heven : (n - s) % 2 = 0) :
    ∃ σ : Fin ((s - 1) + 1) → Matching (Fin n),
      IsKDynamics (pathGraph n) (pathProfile n).rank 1 σ ∧
        σ ⟨0, by omega⟩ = waveMatch n s 0 (Or.inr rfl) hs heven ∧
        σ ⟨s - 1, by omega⟩ = waveMatch n (s - 2) 0 (Or.inr rfl) (by omega) (by omega) := by
  let σ : Fin ((s - 1) + 1) → Matching (Fin n) := fun t =>
    waveMatch n s t.val (by have := t.isLt; omega) hs heven
  refine ⟨σ, ⟨isAcceptable_waveMatch n s 0 (Or.inr rfl) hs heven, fun t => ?_⟩, rfl, ?_⟩
  · exact wave_step_mid n s t.val (by have := t.isLt; omega) hs heven
  · exact wave_step_end n s hs2 hs heven

/-- Induction over remaining prefix length `s`: from `waveMatch n s 0` there is a `1`-dynamics
of length `s ^ 2 / 4`. -/
private theorem exists_waves_from (n : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ n) (heven : (n - s) % 2 = 0),
      ∃ σ : Fin (s ^ 2 / 4 + 1) → Matching (Fin n),
        IsKDynamics (pathGraph n) (pathProfile n).rank 1 σ ∧
          σ ⟨0, by omega⟩ = waveMatch n s 0 (Or.inr rfl) hs heven := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs heven
    by_cases hs2 : s < 2
    · have h0 : s ^ 2 / 4 = 0 := by
        have : s = 0 ∨ s = 1 := by omega
        rcases this with rfl | rfl <;> decide
      refine ⟨fun _ => waveMatch n s 0 (Or.inr rfl) hs heven, ⟨?_, fun t => ?_⟩, rfl⟩
      · exact isAcceptable_waveMatch n s 0 (Or.inr rfl) hs heven
      · exfalso; have := t.isLt; omega
    · have hs_ge2 : 2 ≤ s := by omega
      obtain ⟨σ1, hσ1, hσ1_0, hσ1_end⟩ := exists_wave_dynamics n s hs_ge2 hs heven
      obtain ⟨σ2, hσ2, hσ2_0⟩ := ih (s - 2) (by omega) (by omega) (by omega)
      obtain ⟨σ, hσ, hσ0, _⟩ := isKDynamics_append hσ1 hσ2 (hσ1_end.trans hσ2_0.symm)
      have hlen : (s - 1) + (s - 2) ^ 2 / 4 = s ^ 2 / 4 := by
        have hsq : s ^ 2 = (s - 2) ^ 2 + 4 * (s - 1) := by
          obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
          have h1 : t + 2 - 2 = t := by omega
          have h2 : t + 2 - 1 = t + 1 := by omega
          rw [h1, h2, sq, sq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [hsq, Nat.add_mul_div_left _ _ (by omega)]
        omega
      refine ⟨fun t => σ ⟨t.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · exact hσ.1
      · intro t; exact hσ.2 ⟨t.val, by have := t.isLt; omega⟩
      · exact hσ0.trans hσ1_0

/-- **Theorem 2, Part 2 (Exact Path Tightness):**
For every `n ≥ 1`, on the path graph `P_n`, there exist a strict profile and a `1`-dynamics
starting from `emptyMatching` of length **exactly** `n ^ 2 / 4`. -/
theorem exists_dynamics_path_eq_sq_div_four (n : ℕ) :
    ∃ (p : GraphProfile (pathGraph n)) (σ : Fin (n ^ 2 / 4 + 1) → Matching (Fin n)),
      IsKDynamics (pathGraph n) p.rank 1 σ ∧ σ ⟨0, by omega⟩ = emptyMatching (Fin n) := by
  obtain ⟨σ, hσ, hσ0⟩ := exists_waves_from n n le_rfl (by simp)
  exact ⟨pathProfile n, σ, hσ, hσ0.trans (waveMatch_zero_eq_empty n)⟩

end PathTightness

section ForestUpperBound

open SimpleGraph

section CompLemmas

variable {α : Type*}

/-- The `b`-side component of `T` after deleting edge `s(a, b)`. -/
private def comp (T : SimpleGraph α) (a b : α) : Set α :=
  { z | (T.deleteEdges {s(a, b)}).Reachable b z }

private theorem mem_comp_self (T : SimpleGraph α) (a b : α) : b ∈ comp T a b :=
  Reachable.refl b

private theorem not_mem_comp_left {T : SimpleGraph α} (hT : T.IsAcyclic) {a b : α}
    (hab : T.Adj a b) : a ∉ comp T a b := by
  intro hreach
  have hbr : T.IsBridge s(a, b) := (isAcyclic_iff_forall_adj_isBridge.mp hT) hab
  rw [isBridge_iff_adj_and_forall_walk_mem_edges] at hbr
  obtain ⟨p⟩ := hreach
  have hp_in : s(a, b) ∈ (p.reverse.mapLe (deleteEdges_le _)).edges :=
    hbr.2 (p.reverse.mapLe (deleteEdges_le _))
  rw [Walk.edges_map, List.mem_map] at hp_in
  obtain ⟨e, he_mem, he_eq⟩ := hp_in
  have he : e = s(a, b) := by simpa using he_eq
  rw [he] at he_mem
  have hadj := (deleteEdges_adj.mp (p.reverse.adj_of_mem_edges he_mem)).2
  exact hadj (Set.mem_singleton _)

private theorem disjoint_comp_symm {T : SimpleGraph α} (hT : T.IsAcyclic) {a b : α}
    (hab : T.Adj a b) : Disjoint (comp T a b) (comp T b a) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have hba : (T.deleteEdges {s(a, b)}).Reachable a z := by
    unfold comp at h2; simp only [Set.mem_setOf_eq] at h2
    rwa [Sym2.eq_swap] at h2
  exact not_mem_comp_left hT hab (h1.trans hba.symm)

/-- Any walk in `T.deleteEdges {s(x, y)}` starting at `y` never visits `x`, so every edge on it
survives in `T.deleteEdges {s(x, w)}` as well. -/
private theorem reachable_delete_other_of_mem_comp {T : SimpleGraph α} (hT : T.IsAcyclic)
    {x y w z : α} (hxy : T.Adj x y) (hz : z ∈ comp T x y) :
    (T.deleteEdges {s(x, w)}).Reachable y z := by
  obtain ⟨p⟩ := hz
  have htr : ∀ {u v : α} (q : (T.deleteEdges {s(x, y)}).Walk u v),
      u ∈ comp T x y → (T.deleteEdges {s(x, w)}).Reachable u v := by
    intro u v q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons u' v' w' hadj rest ih =>
      intro hu'
      have hv' : v' ∈ comp T x y := hu'.trans hadj.reachable
      have hux : u' ≠ x := fun h => not_mem_comp_left hT hxy (h ▸ hu')
      have hvx : v' ≠ x := fun h => not_mem_comp_left hT hxy (h ▸ hv')
      have hne : s(u', v') ≠ s(x, w) := by
        intro h
        have hmem : x ∈ s(u', v') := h ▸ Sym2.mem_mk_left x w
        rw [Sym2.mem_iff] at hmem
        exact hmem.elim (Ne.symm hux) (Ne.symm hvx)
      have hadj' : (T.deleteEdges {s(x, w)}).Adj u' v' := ⟨hadj.1, by simp [hne]⟩
      exact hadj'.reachable.trans (ih hv')
  exact htr p (mem_comp_self T x y)

private theorem disjoint_comp_of_ne {T : SimpleGraph α} (hT : T.IsAcyclic)
    {x w y : α} (hxw : T.Adj x w) (hxy : T.Adj x y) (hwy : w ≠ y) :
    Disjoint (comp T x w) (comp T x y) := by
  rw [Set.disjoint_left]
  intro z hzw hzy
  have hyz : (T.deleteEdges {s(x, w)}).Reachable y z :=
    reachable_delete_other_of_mem_comp hT hxy hzy
  have hyx : (T.deleteEdges {s(x, w)}).Adj y x := by
    rw [deleteEdges_adj]
    refine ⟨hxy.symm, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxw.ne h2
    · exact hwy h1.symm
  exact not_mem_comp_left hT hxw ((hzw.trans hyz.symm).trans hyx.reachable)

private theorem eq_of_adj_mem_comp {T : SimpleGraph α} (hT : T.IsAcyclic)
    {x w v : α} (hxw : T.Adj x w) (hxv : T.Adj x v) (hv : v ∈ comp T x w) : v = w := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_comp_of_ne hT hxw hxv (Ne.symm hne)) hv (mem_comp_self T x v)

private theorem mem_insert_comp_of_adj {T : SimpleGraph α} (hT : T.IsAcyclic)
    {x w u z : α} (hxw : T.Adj x w) (hu : u ∈ comp T x w) (huz : T.Adj u z) :
    z ∈ insert x (comp T x w) := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  · right
    have hux : u ≠ x := fun h => not_mem_comp_left hT hxw (h ▸ hu)
    have hne : s(u, z) ≠ s(x, w) := by
      intro h
      have hmem : x ∈ s(u, z) := h ▸ Sym2.mem_mk_left x w
      rw [Sym2.mem_iff] at hmem
      exact hmem.elim (Ne.symm hux) (Ne.symm hzx)
    exact hu.trans (show (T.deleteEdges {s(x, w)}).Adj u z from ⟨huz, by simp [hne]⟩).reachable

private theorem comp_subset_of_adj {T : SimpleGraph α} (hT : T.IsAcyclic)
    {u v w : α} (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    comp T v w ⊆ comp T u v := by
  intro z hz
  have h1 : (T.deleteEdges {s(u, v)}).Reachable w z := by
    have := reachable_delete_other_of_mem_comp (w := u) hT hvw hz
    rwa [Sym2.eq_swap] at this
  have h2 : (T.deleteEdges {s(u, v)}).Adj v w := by
    rw [deleteEdges_adj]
    refine ⟨hvw, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv.ne h1.symm
    · exact hwu h2
  exact h2.reachable.trans h1

private theorem comp_subset_reachable {T : SimpleGraph α} {a b : α} :
    comp T a b ⊆ { z | T.Reachable b z } := fun _ hz =>
  hz.mono (deleteEdges_le _)

/-- A simple cycle `v : Fin m → α` (`m ≥ 3`) contradicts `T.IsAcyclic` via `not_mem_comp_left`. -/
private theorem not_isAcyclic_of_fin_cycle {T : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, T.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ¬ T.IsAcyclic := by
  intro hT
  have hadj01 : T.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := by
    have h := hv_adj ⟨0, by omega⟩
    have hmod : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  have hchain : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m),
      v ⟨j, hjm⟩ ∈ comp T (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ k ih =>
      intro hj1 hkm
      by_cases hk0 : k = 0
      · subst hk0; exact mem_comp_self T _ _
      · have hprev := ih (by omega) (by omega)
        have hadjk : T.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hkm⟩) := by
          have h := hv_adj ⟨k, by omega⟩
          have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hkm
          simpa [hmod] using h
        have hmem := mem_insert_comp_of_adj hT hadj01 hprev hadjk
        rcases hmem with heq | hcomp
        · exfalso
          have := congrArg Fin.val (hv_inj heq); dsimp at this; omega
        · exact hcomp
  have hlast := hchain (m - 1) (by omega) (by omega)
  have hadj_end : T.Adj (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) := by
    have h := hv_adj ⟨m - 1, by omega⟩
    have hmod : (m - 1 + 1) % m = 0 := by
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    simpa [hmod] using h
  have hne : s(v ⟨m - 1, by omega⟩, v ⟨0, by omega⟩) ≠
      s(v ⟨0, by omega⟩, v ⟨1, by omega⟩) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val (hv_inj h1); dsimp at this; omega
    · have := congrArg Fin.val (hv_inj h1); dsimp at this; omega
  exact not_mem_comp_left hT hadj01
    (hlast.trans (show (T.deleteEdges {s(v ⟨0, by omega⟩, v ⟨1, by omega⟩)}).Adj
      (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) from ⟨hadj_end, by simp [hne]⟩).reachable)

end CompLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Edge preference relation on a forest `T`: `e₁ ◁ e₂` iff `e₁ = s(x, y₁)` and `e₂ = s(x, y₂)`
are edges of `T` sharing `x` with `rank x y₂ < rank x y₁`. -/
private def edgeLt (T : SimpleGraph α) (rank : α → α → ℕ) (e₁ e₂ : Sym2 α) : Prop :=
  ∃ x y₁ y₂ : α, e₁ = s(x, y₁) ∧ e₂ = s(x, y₂) ∧
    T.Adj x y₁ ∧ T.Adj x y₂ ∧ rank x y₂ < rank x y₁

private theorem wellFounded_of_no_cycle {β : Type*} [Fintype β] {r : β → β → Prop}
    (hno : ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → β),
      (∀ i : Fin m, r (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) (c i)) → False) :
    WellFounded r := by
  classical
  refine WellFounded.intro fun x0 => ?_
  by_contra hnot
  have hstep : ∀ y, ¬ Acc r y → ∃ z, r z y ∧ ¬ Acc r z := by
    intro y hy; by_contra hall; push_neg at hall; exact hy (Acc.intro y hall)
  let stepFn : {y : β // ¬ Acc r y} → {y : β // ¬ Acc r y} := fun prev =>
    ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).2⟩
  let chain : ℕ → {y : β // ¬ Acc r y} := fun n => Nat.iterate stepFn n ⟨x0, hnot⟩
  have hchain : ∀ n, r (chain (n + 1)).1 (chain n).1 := fun n => by
    have hspec := Classical.choose_spec (hstep (chain n).1 (chain n).2)
    simpa [chain, Function.iterate_succ_apply', stepFn] using hspec.1
  obtain ⟨a', b', hab', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card β + 1) => (chain i.val).1) (by simp)
  have hlt : a'.val < b'.val ∨ b'.val < a'.val :=
    Nat.lt_or_gt_of_ne (fun h => hab' (Fin.ext h))
  rcases hlt with h | h
  · refine hno (b'.val - a'.val) (by omega) (fun i => (chain (a'.val + i.val)).1) fun i => ?_
    have hi := i.isLt
    by_cases hlast : i.val + 1 = b'.val - a'.val
    · have hmod : (i.val + 1) % (b'.val - a'.val) = 0 := by rw [hlast, Nat.mod_self]
      have h2 : (chain (a'.val + i.val + 1)).1 = (chain a'.val).1 := by
        have : a'.val + i.val + 1 = b'.val := by omega
        rw [this, ← heq]
      simpa [hmod, h2] using hchain (a'.val + i.val)
    · have hmod : (i.val + 1) % (b'.val - a'.val) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod, Nat.add_assoc] using hchain (a'.val + i.val)
  · refine hno (a'.val - b'.val) (by omega) (fun i => (chain (b'.val + i.val)).1) fun i => ?_
    have hi := i.isLt
    by_cases hlast : i.val + 1 = a'.val - b'.val
    · have hmod : (i.val + 1) % (a'.val - b'.val) = 0 := by rw [hlast, Nat.mod_self]
      have h2 : (chain (b'.val + i.val + 1)).1 = (chain b'.val).1 := by
        have : b'.val + i.val + 1 = a'.val := by omega
        rw [this, heq]
      simpa [hmod, h2] using hchain (b'.val + i.val)
    · have hmod : (i.val + 1) % (a'.val - b'.val) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod, Nat.add_assoc] using hchain (b'.val + i.val)

omit [DecidableEq α] in
private theorem edgeLt_wf {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ) :
    WellFounded (edgeLt T rank) := by
  classical
  refine wellFounded_of_no_cycle fun m0 hm0 c0 hc0 => ?_
  let P : ℕ → Prop := fun m => ∃ h : 0 < m, ∃ c : Fin m → Sym2 α,
    ∀ i : Fin m, edgeLt T rank (c ⟨(i.val + 1) % m, Nat.mod_lt _ h⟩) (c i)
  have hexP : ∃ m, P m := ⟨m0, hm0, c0, hc0⟩
  have hspecP : P (Nat.find hexP) := Nat.find_spec hexP
  have hmin : ∀ k < Nat.find hexP, ¬ P k := fun k hk => Nat.find_min hexP hk
  generalize Nat.find hexP = m at hspecP hmin
  obtain ⟨hm_pos, c, hc⟩ := hspecP
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  have h_piv : ∀ i : Fin m, ∃ x y1 y2, c (nxt i) = s(x, y1) ∧ c i = s(x, y2) ∧
      T.Adj x y1 ∧ T.Adj x y2 ∧ rank x y2 < rank x y1 := fun i => hc i
  let x : Fin m → α := fun i => Classical.choose (h_piv i)
  let y1 : Fin m → α := fun i => Classical.choose (Classical.choose_spec (h_piv i))
  let y2 : Fin m → α := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (h_piv i)))
  have hspec : ∀ i : Fin m, c (nxt i) = s(x i, y1 i) ∧ c i = s(x i, y2 i) ∧
      T.Adj (x i) (y1 i) ∧ T.Adj (x i) (y2 i) ∧ rank (x i) (y2 i) < rank (x i) (y1 i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_piv i)))
  have hm_ne1 : m ≠ 1 := by
    intro h1
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hn : nxt i0 = i0 := Fin.ext (by dsimp [nxt, i0]; rw [h1])
    have hsp := hspec i0
    rw [hn] at hsp
    have heq : s(x i0, y1 i0) = s(x i0, y2 i0) := hsp.1.symm.trans hsp.2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h] at hsp; exact Nat.lt_irrefl _ hsp.2.2.2.2
    · exact hsp.2.2.2.1.ne h
  have hm_ne2 : m ≠ 2 := by
    intro h2
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hn0 : nxt i0 = i1 := Fin.ext (by dsimp [nxt, i0, i1]; rw [h2])
    have hn1 : nxt i1 = i0 := Fin.ext (by dsimp [nxt, i0, i1]; rw [h2])
    have h0 := hspec i0; have h1 := hspec i1
    rw [hn0] at h0; rw [hn1] at h1
    have hc1 : s(x i0, y1 i0) = s(x i1, y2 i1) := h0.1.symm.trans h1.2.1
    have hc0 : s(x i1, y1 i1) = s(x i0, y2 i0) := h1.1.symm.trans h0.2.1
    rw [Sym2.eq_iff] at hc1 hc0
    rcases hc1 with ⟨hx, hy⟩ | ⟨hx1, hx2⟩
    · rcases hc0 with ⟨_, hy0⟩ | ⟨hx0, _⟩
      · have hr0 := h0.2.2.2.2; have hr1 := h1.2.2.2.2
        rw [hx, hy, ← hy0] at hr0; omega
      · rw [← hx] at hx0; exact h0.2.2.2.1.ne hx0
    · rcases hc0 with ⟨hx0, _⟩ | ⟨_, hy0⟩
      · rw [hx0] at hx2; exact h0.2.2.1.ne hx2.symm
      · have hy12 : y1 i1 = y2 i1 := hy0.trans hx1
        have hr1 := h1.2.2.2.2
        rw [hy12] at hr1
        exact Nat.lt_irrefl _ hr1
  have hm3 : 3 ≤ m := by omega
  have hx_inj : Function.Injective x := by
    intro a b hab
    by_contra hne
    wlog hlt : a.val < b.val generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have ha := hspec a; have hb := hspec b
    rw [hab] at ha
    by_cases hcmp : rank (x b) (y2 a) < rank (x b) (y1 b)
    · have hcut : edgeLt T rank (c (nxt b)) (c a) :=
        ⟨x b, y1 b, y2 a, hb.1, ha.2.1, hb.2.2.1, ha.2.2.2.1, hcmp⟩
      let d := m - (b.val - a.val)
      have hd_pos : 0 < d := by have := b.isLt; omega
      have hd_lt : d < m := by omega
      refine hmin d hd_lt ⟨hd_pos, fun i => c ⟨(b.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
      intro i
      have hi := i.isLt
      by_cases hlast : i.val + 1 = d
      · have hmod1 : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have h1 : (b.val + 1 + 0) % m = (b.val + 1) % m := by simp
        have h2 : (b.val + 1 + i.val) % m = a.val := by
          have : b.val + 1 + i.val = a.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        simpa [hmod1, h1, h2, nxt] using hcut
      · have hmod1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hc ⟨(b.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩
        have hidx : ((b.val + 1 + i.val) % m + 1) % m = (b.val + 1 + (i.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod1, hidx, nxt] using hstep
    · have hcmp2 : rank (x b) (y2 b) < rank (x b) (y1 a) := by omega
      have hcut : edgeLt T rank (c (nxt a)) (c b) :=
        ⟨x b, y1 a, y2 b, ha.1, hb.2.1, ha.2.2.1, hb.2.2.2.1, hcmp2⟩
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by have := b.isLt; omega
      refine hmin d hd_lt ⟨hd_pos, fun i => c ⟨(a.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
      intro i
      have hi := i.isLt
      by_cases hlast : i.val + 1 = d
      · have hmod1 : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have h1 : (a.val + 1 + 0) % m = (a.val + 1) % m := by simp
        have h2 : (a.val + 1 + i.val) % m = b.val := by
          have : a.val + 1 + i.val = b.val := by omega
          rw [this, Nat.mod_eq_of_lt b.isLt]
        simpa [hmod1, h1, h2, nxt] using hcut
      · have hmod1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hc ⟨(a.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩
        have hidx : ((a.val + 1 + i.val) % m + 1) % m = (a.val + 1 + (i.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod1, hidx, nxt] using hstep
  have hx_adj : ∀ i : Fin m, T.Adj (x i) (x (nxt i)) := by
    intro i
    have hi := hspec i; have hn := hspec (nxt i)
    have heq : s(x i, y1 i) = s(x (nxt i), y2 (nxt i)) := hi.1.symm.trans hn.2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, _⟩ | ⟨_, hy⟩
    · exfalso
      have hfin := hx_inj hx
      have hval := congrArg Fin.val hfin
      dsimp [nxt] at hval
      have := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [← hy]; exact hi.2.2.1
  exact not_isAcyclic_of_fin_cycle hm3 x hx_inj hx_adj hT

omit [Fintype α] in
/-- Every vertex reachable from `u` in `T` lies in either `comp T v u` or `comp T u v`. -/
private theorem mem_comp_or_comp {T : SimpleGraph α} {u v a : α}
    (hreach : T.Reachable u a) :
    a ∈ comp T v u ∨ a ∈ comp T u v := by
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hp : p.val.IsPath := p.2
  by_cases hmem : s(u, v) ∈ p.val.edges
  · right
    -- `p` is a path starting at `u` containing edge `s(u, v)`, so its first step must be `u → v`
    cases hpw : p.val with
    | nil => simp [hpw] at hmem
    | @cons _ b _ hadj rest =>
      rw [hpw] at hp hmem
      rw [Walk.cons_isPath_iff] at hp
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hin
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨huv', _⟩
        · have hnot : s(u, v) ∉ rest.edges := fun h =>
            hp.2 (Walk.fst_mem_support_of_mem_edges rest h)
          have hdel : ∀ {x y : α} (q : T.Walk x y), s(u, v) ∉ q.edges →
              (T.deleteEdges {s(u, v)}).Reachable x y := by
            intro x y q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons x' y' z' ha r ih =>
              intro hne
              rw [Walk.edges_cons, List.mem_cons, not_or] at hne
              have ha' : (T.deleteEdges {s(u, v)}).Adj x' y' := by
                rw [deleteEdges_adj]; exact ⟨ha, by simp [Ne.symm hne.1]⟩
              exact ha'.reachable.trans (ih hne.2)
          exact hdel rest hnot
        · exact absurd huv' hadj.ne
      · exact absurd (Walk.fst_mem_support_of_mem_edges rest hin) hp.2
  · left
    have hdel : ∀ {x y : α} (q : T.Walk x y), s(u, v) ∉ q.edges →
        (T.deleteEdges {s(v, u)}).Reachable x y := by
      intro x y q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons x' y' z' ha r ih =>
        intro hne
        rw [Walk.edges_cons, List.mem_cons, not_or] at hne
        have ha' : (T.deleteEdges {s(v, u)}).Adj x' y' := by
          rw [deleteEdges_adj]
          refine ⟨ha, fun h => ?_⟩
          rw [Set.mem_singleton_iff] at h
          exact hne.1 (Sym2.eq_swap.trans h.symm)
        exact ha'.reachable.trans (ih hne.2)
    exact hdel p.val hmem

open Classical in
/-- Helper picking the best side of edge `e = s(u, v)` at endpoint `u` during WF recursion. -/
private noncomputable def bestSideAux (T : SimpleGraph α) (rank : α → α → ℕ)
    {e : Sym2 α} (rec : ∀ e', edgeLt T rank e' e → Finset α)
    (u v : α) (he : e = s(u, v)) (huv : T.Adj u v) : Finset α :=
  let S : Finset α := Finset.univ.filter (fun z => T.Adj u z ∧ rank u v < rank u z)
  if hS : S.Nonempty then
    let f : α → ℕ := fun z =>
      if hz : T.Adj u z ∧ rank u v < rank u z then
        (rec s(u, z) ⟨u, z, v, rfl, he, hz.1, huv, hz.2⟩).card
      else 0
    let zstar := Classical.choose (Finset.exists_max_image S f hS)
    have hzmem : zstar ∈ S := (Classical.choose_spec (Finset.exists_max_image S f hS)).1
    have hzprop : T.Adj u zstar ∧ rank u v < rank u zstar := (Finset.mem_filter.mp hzmem).2
    rec s(u, zstar) ⟨u, zstar, v, rfl, he, hzprop.1, huv, hzprop.2⟩
  else {u}

open Classical in
/-- Winning vertex set `VSet e` on a forest `T`, defined by well-founded recursion on `edgeLt`. -/
private noncomputable def VSet (T : SimpleGraph α) (hT : T.IsAcyclic) (rank : α → α → ℕ) :
    Sym2 α → Finset α :=
  (edgeLt_wf hT rank).fix fun e rec =>
    if h : ∃ u v, e = s(u, v) ∧ T.Adj u v then
      let u := Classical.choose h
      let v := Classical.choose (Classical.choose_spec h)
      let huv := Classical.choose_spec (Classical.choose_spec h)
      bestSideAux T rank rec u v huv.1 huv.2 ∪
        bestSideAux T rank rec v u (huv.1.trans Sym2.eq_swap) huv.2.symm
    else ∅

private def IsBestSide (T : SimpleGraph α) (hT : T.IsAcyclic) (rank : α → α → ℕ)
    (u v : α) (B : Finset α) : Prop :=
  (B = {u} ∧ ∀ z, T.Adj u z → ¬ rank u v < rank u z) ∨
  (∃ z, T.Adj u z ∧ rank u v < rank u z ∧ B = VSet T hT rank s(u, z) ∧
    ∀ z', T.Adj u z' → rank u v < rank u z' → (VSet T hT rank s(u, z')).card ≤ B.card)

open Classical in
private theorem bestSideAux_isBestSide (T : SimpleGraph α) (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {e : Sym2 α} {u v : α} (he : e = s(u, v)) (huv : T.Adj u v) :
    IsBestSide T hT rank u v
      (bestSideAux T rank (fun e' _ => VSet T hT rank e') u v he huv) := by
  unfold bestSideAux
  set S : Finset α := Finset.univ.filter (fun z => T.Adj u z ∧ rank u v < rank u z)
  by_cases hS : S.Nonempty
  · rw [dif_pos hS]
    right
    let f : α → ℕ := fun z =>
      if hz : T.Adj u z ∧ rank u v < rank u z then (VSet T hT rank s(u, z)).card else 0
    have hsp := Classical.choose_spec (Finset.exists_max_image S f hS)
    let zstar := Classical.choose (Finset.exists_max_image S f hS)
    have hzprop : T.Adj u zstar ∧ rank u v < rank u zstar := (Finset.mem_filter.mp hsp.1).2
    refine ⟨zstar, hzprop.1, hzprop.2, rfl, fun z' hz' hlt' => ?_⟩
    have hle := hsp.2 z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz', hlt'⟩)
    have hzz' : T.Adj u z' ∧ rank u v < rank u z' := ⟨hz', hlt'⟩
    dsimp only [f] at hle
    rw [dif_pos hzz', dif_pos hzprop] at hle
    exact hle
  · rw [dif_neg hS]
    left
    refine ⟨rfl, fun z hz hlt => ?_⟩
    exact hS ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hlt⟩⟩

open Classical in
private theorem VSet_spec {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {u v : α} (huv : T.Adj u v) :
    ∃ Bu Bv : Finset α,
      VSet T hT rank s(u, v) = Bu ∪ Bv ∧
      IsBestSide T hT rank u v Bu ∧
      IsBestSide T hT rank v u Bv := by
  have hfix := WellFounded.fix_eq (edgeLt_wf hT rank)
    (fun e rec =>
      if h : ∃ u' v', e = s(u', v') ∧ T.Adj u' v' then
        let u' := Classical.choose h
        let v' := Classical.choose (Classical.choose_spec h)
        let huv' := Classical.choose_spec (Classical.choose_spec h)
        bestSideAux T rank rec u' v' huv'.1 huv'.2 ∪
          bestSideAux T rank rec v' u' (huv'.1.trans Sym2.eq_swap) huv'.2.symm
      else ∅) s(u, v)
  have hex : ∃ u' v', s(u, v) = s(u', v') ∧ T.Adj u' v' := ⟨u, v, rfl, huv⟩
  change VSet T hT rank s(u, v) = _ at hfix
  rw [dif_pos hex] at hfix
  let u' := Classical.choose hex
  let v' := Classical.choose (Classical.choose_spec hex)
  have huv' := Classical.choose_spec (Classical.choose_spec hex)
  let Bu' := bestSideAux T rank (fun e' _ => VSet T hT rank e') u' v' huv'.1 huv'.2
  let Bv' := bestSideAux T rank (fun e' _ => VSet T hT rank e') v' u' (huv'.1.trans Sym2.eq_swap) huv'.2.symm
  have hfix' : VSet T hT rank s(u, v) = Bu' ∪ Bv' := hfix
  have hBu' : IsBestSide T hT rank u' v' Bu' := bestSideAux_isBestSide T hT rank huv'.1 huv'.2
  have hBv' : IsBestSide T hT rank v' u' Bv' :=
    bestSideAux_isBestSide T hT rank (huv'.1.trans Sym2.eq_swap) huv'.2.symm
  have heq : s(u, v) = s(u', v') := huv'.1
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · exact ⟨Bu', Bv', hfix', hu' ▸ hv' ▸ hBu', hu' ▸ hv' ▸ hBv'⟩
  · exact ⟨Bv', Bu', hfix'.trans (Finset.union_comm Bu' Bv'), hu' ▸ hv' ▸ hBv', hu' ▸ hv' ▸ hBu'⟩

private theorem mem_VSet_left {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ) :
    ∀ e : Sym2 α, ∀ {u v : α}, e = s(u, v) → T.Adj u v → u ∈ VSet T hT rank e := by
  intro e
  induction e using (edgeLt_wf hT rank).induction with
  | h e ih =>
    intro u v he huv
    subst he
    obtain ⟨Bu, Bv, hEq, hBu, _⟩ := VSet_spec hT rank huv
    rw [hEq, Finset.mem_union]
    left
    rcases hBu with ⟨rfl, _⟩ | ⟨z, huz, hlt, rfl, _⟩
    · exact Finset.mem_singleton_self u
    · exact ih s(u, z) ⟨u, z, v, rfl, rfl, huz, huv, hlt⟩ rfl huz

private theorem mem_VSet_right {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {u v : α} (huv : T.Adj u v) : v ∈ VSet T hT rank s(u, v) := by
  rw [Sym2.eq_swap]; exact mem_VSet_left hT rank s(v, u) rfl huv.symm

private theorem VSet_subset_reachable {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ) :
    ∀ e : Sym2 α, ∀ {u v a : α}, e = s(u, v) → T.Adj u v →
      a ∈ VSet T hT rank e → T.Reachable u a := by
  intro e
  induction e using (edgeLt_wf hT rank).induction with
  | h e ih =>
    intro u v a he huv ha
    subst he
    obtain ⟨Bu, Bv, hEq, hBu, hBv⟩ := VSet_spec hT rank huv
    rw [hEq, Finset.mem_union] at ha
    rcases ha with ha | ha
    · rcases hBu with ⟨rfl, _⟩ | ⟨z, huz, hlt, rfl, _⟩
      · rw [Finset.mem_singleton] at ha; subst ha; exact Reachable.refl _
      · exact ih s(u, z) ⟨u, z, v, rfl, rfl, huz, huv, hlt⟩ rfl huz ha
    · rcases hBv with ⟨rfl, _⟩ | ⟨z, hvz, hlt, rfl, _⟩
      · rw [Finset.mem_singleton] at ha; subst ha; exact huv.reachable
      · exact huv.reachable.trans (ih s(v, z) ⟨v, z, u, rfl, Sym2.eq_swap, hvz, huv.symm, hlt⟩ rfl hvz ha)

private theorem disjoint_comp_of_rank_lt {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ) :
    ∀ e : Sym2 α, ∀ {x y w a : α}, e = s(x, y) → T.Adj x y → T.Adj x w →
      rank x w < rank x y → a ∈ VSet T hT rank e → a ∉ comp T x w := by
  intro e
  induction e using (edgeLt_wf hT rank).induction with
  | h e ih =>
    intro x y w a he hxy hxw hlt ha
    subst he
    have hwy : w ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    obtain ⟨Bx, By, hEq, hBx, hBy⟩ := VSet_spec hT rank hxy
    rw [hEq, Finset.mem_union] at ha
    rcases ha with ha | ha
    · rcases hBx with ⟨rfl, _⟩ | ⟨z, hxz, hltz, rfl, _⟩
      · rw [Finset.mem_singleton] at ha; subst ha; exact not_mem_comp_left hT hxw
      · exact ih s(x, z) ⟨x, z, y, rfl, rfl, hxz, hxy, hltz⟩ rfl hxz hxw (lt_trans hlt hltz) ha
    · rcases hBy with ⟨rfl, _⟩ | ⟨z, hyz, hltz, rfl, _⟩
      · rw [Finset.mem_singleton] at ha; subst ha
        exact Set.disjoint_right.mp (disjoint_comp_of_ne hT hxw hxy hwy) (mem_comp_self T x a)
      · have hnot_yx : a ∉ comp T y x :=
          ih s(y, z) ⟨y, z, x, rfl, Sym2.eq_swap, hyz, hxy.symm, hltz⟩ rfl hyz hxy.symm hltz ha
        have hreach : T.Reachable x a :=
          hxy.reachable.trans (VSet_subset_reachable hT rank s(y, z) rfl hyz ha)
        have hxy_mem : a ∈ comp T x y :=
          (mem_comp_or_comp hreach).resolve_left hnot_yx
        exact Set.disjoint_right.mp (disjoint_comp_of_ne hT hxw hxy hwy) hxy_mem

private theorem mem_comp_of_isBestSide {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {u v a : α} (huv : T.Adj u v) {Bu : Finset α} (hBu : IsBestSide T hT rank u v Bu)
    (ha : a ∈ Bu) : a ∈ comp T v u := by
  rcases hBu with ⟨rfl, _⟩ | ⟨z, huz, hlt, rfl, _⟩
  · rw [Finset.mem_singleton] at ha; subst ha; exact mem_comp_self T v a
  · have hnot : a ∉ comp T u v := disjoint_comp_of_rank_lt hT rank s(u, z) rfl huz huv hlt ha
    have hreach : T.Reachable u a := VSet_subset_reachable hT rank s(u, z) rfl huz ha
    exact (mem_comp_or_comp hreach).resolve_right hnot

private theorem mem_VSet_far_endpoint_imp_rank_lt {T : SimpleGraph α} (hT : T.IsAcyclic)
    (rank : α → α → ℕ) :
    ∀ e : Sym2 α, ∀ {u v x w y : α}, e = s(u, v) → T.Adj u v →
      T.Adj x w → T.Adj x y → w ≠ y →
      u ∈ insert x (comp T x w) → v ∈ insert x (comp T x w) →
      y ∈ VSet T hT rank e → rank x w < rank x y := by
  intro e
  induction e using (edgeLt_wf hT rank).induction with
  | h e ih =>
    intro u v x w y he huv hxw hxy hwy hu hv hy
    subst he
    have hy_not_in : y ∉ insert x (comp T x w) := by
      rintro (rfl | hyc)
      · exact hxy.ne rfl
      · exact Set.disjoint_left.mp (disjoint_comp_of_ne hT hxw hxy hwy) hyc (mem_comp_self T x y)
    have hside : ∀ {a b : α}, T.Adj a b → a ∈ insert x (comp T x w) → b ∈ insert x (comp T x w) →
        ∀ {Ba : Finset α}, IsBestSide T hT rank a b Ba → y ∈ Ba →
        (∀ e', edgeLt T rank e' s(a, b) → ∀ {u' v' w' : α}, e' = s(u', v') → T.Adj u' v' →
          T.Adj x w' → w' ≠ y → u' ∈ insert x (comp T x w') → v' ∈ insert x (comp T x w') →
          y ∈ VSet T hT rank e' → rank x w' < rank x y) →
        rank x w < rank x y := by
      intro a b hab ha hb Ba hBa hyBa ih'
      rcases hBa with ⟨rfl, _⟩ | ⟨z, haz, hlt, rfl, _⟩
      · rw [Finset.mem_singleton] at hyBa; subst hyBa; exact absurd ha hy_not_in
      · by_cases hax : a = x
        · subst hax
          have hbw : b = w := by
            rcases hb with rfl | hbc
            · exact absurd rfl hab.ne
            · exact eq_of_adj_mem_comp hT hxw hab hbc
          subst hbw
          by_cases hzy : z = y
          · subst hzy; exact hlt
          · have hlt2 : rank a z < rank a y :=
              ih' s(a, z) ⟨a, z, b, rfl, rfl, haz, hab, hlt⟩ rfl haz haz hzy
                (Or.inl rfl) (Or.inr (mem_comp_self T a z)) hyBa
            exact lt_trans hlt hlt2
        · have hac : a ∈ comp T x w := ha.resolve_left hax
          have hzc : z ∈ insert x (comp T x w) := mem_insert_comp_of_adj hT hxw hac haz
          exact ih' s(a, z) ⟨a, z, b, rfl, rfl, haz, hab, hlt⟩ rfl haz hxw hwy ha hzc hyBa
    obtain ⟨Bu, Bv, hEq, hBu, hBv⟩ := VSet_spec hT rank huv
    rw [hEq, Finset.mem_union] at hy
    rcases hy with hyu | hyv
    · exact hside huv hu hv hBu hyu (fun e' hlt' => fun he' h' hxw' hwy' hu' hv' hy' =>
        ih e' hlt' he' h' hxw' hxy hwy' hu' hv' hy')
    · exact hside huv.symm hv hu hBv hyv (fun e' hlt' => fun he' h' hxw' hwy' hu' hv' hy' =>
        ih e' (by rwa [Sym2.eq_swap]) he' h' hxw' hxy hwy' hu' hv' hy')

/-- Edge weight `w(e) := |VSet(e)| - 1`. -/
private noncomputable def edgeW (T : SimpleGraph α) (hT : T.IsAcyclic) (rank : α → α → ℕ)
    (e : Sym2 α) : ℕ :=
  (VSet T hT rank e).card - 1

private theorem VSet_card_eq_add {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {u v : α} (huv : T.Adj u v) {Bu Bv : Finset α}
    (hEq : VSet T hT rank s(u, v) = Bu ∪ Bv)
    (hBu : IsBestSide T hT rank u v Bu) (hBv : IsBestSide T hT rank v u Bv) :
    (VSet T hT rank s(u, v)).card = Bu.card + Bv.card ∧ 1 ≤ Bu.card ∧ 1 ≤ Bv.card := by
  have hdisj : Disjoint Bu Bv := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.mp (disjoint_comp_symm hT huv.symm)
      (mem_comp_of_isBestSide hT rank huv hBu ha)
      (mem_comp_of_isBestSide hT rank huv.symm hBv hb)
  have hu_mem : u ∈ Bu := by
    rcases hBu with ⟨rfl, _⟩ | ⟨z, huz, _, rfl, _⟩
    · exact Finset.mem_singleton_self u
    · exact mem_VSet_left hT rank s(u, z) rfl huz
  have hv_mem : v ∈ Bv := by
    rcases hBv with ⟨rfl, _⟩ | ⟨z, hvz, _, rfl, _⟩
    · exact Finset.mem_singleton_self v
    · exact mem_VSet_left hT rank s(v, z) rfl hvz
  refine ⟨by rw [hEq, Finset.card_union_of_disjoint hdisj],
    Finset.one_le_card.mpr ⟨u, hu_mem⟩, Finset.one_le_card.mpr ⟨v, hv_mem⟩⟩

private theorem edgeW_ge_step {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {u v : α} (huv : T.Adj u v)
    (mu mv : ℕ)
    (hmu : mu = 0 ∨ ∃ u', T.Adj u u' ∧ rank u v < rank u u' ∧ mu = edgeW T hT rank s(u, u'))
    (hmv : mv = 0 ∨ ∃ v', T.Adj v v' ∧ rank v u < rank v v' ∧ mv = edgeW T hT rank s(v, v')) :
    1 + mu + mv ≤ edgeW T hT rank s(u, v) := by
  obtain ⟨Bu, Bv, hEq, hBu, hBv⟩ := VSet_spec hT rank huv
  obtain ⟨hcard, hBu1, hBv1⟩ := VSet_card_eq_add hT rank huv hEq hBu hBv
  have h1 : mu + 1 ≤ Bu.card := by
    rcases hmu with rfl | ⟨u', hu', hlt', rfl⟩
    · omega
    · rcases hBu with ⟨_, hnone⟩ | ⟨z, _, _, _, hmax⟩
      · exact absurd hlt' (hnone u' hu')
      · have hle := hmax u' hu' hlt'
        unfold edgeW
        have hpos : 1 ≤ (VSet T hT rank s(u, u')).card :=
          Finset.one_le_card.mpr ⟨u, mem_VSet_left hT rank s(u, u') rfl hu'⟩
        omega
  have h2 : mv + 1 ≤ Bv.card := by
    rcases hmv with rfl | ⟨v', hv', hlt', rfl⟩
    · omega
    · rcases hBv with ⟨_, hnone⟩ | ⟨z, _, _, _, hmax⟩
      · exact absurd hlt' (hnone v' hv')
      · have hle := hmax v' hv' hlt'
        unfold edgeW
        have hpos : 1 ≤ (VSet T hT rank s(v, v')).card :=
          Finset.one_le_card.mpr ⟨v, mem_VSet_left hT rank s(v, v') rfl hv'⟩
        omega
  unfold edgeW; omega

/-- For any two vertex-disjoint edges `{a₁, b₁}` and `{a₂, b₂}` in an acyclic graph `T`,
at most `2` of the `4` cross-memberships `a₂ ∈ VSet e₁`, `b₂ ∈ VSet e₁`, `a₁ ∈ VSet e₂`,
`b₁ ∈ VSet e₂` can hold simultaneously. -/
private theorem four_indicators_le_two {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {a₁ b₁ a₂ b₂ : α} (h1 : T.Adj a₁ b₁) (h2 : T.Adj a₂ b₂)
    (ha12 : a₁ ≠ a₂) (hab12 : a₁ ≠ b₂) (hba12 : b₁ ≠ a₂) (hb12 : b₁ ≠ b₂) :
    (if a₂ ∈ VSet T hT rank s(a₁, b₁) then 1 else 0) +
    (if b₂ ∈ VSet T hT rank s(a₁, b₁) then 1 else 0) +
    (if a₁ ∈ VSet T hT rank s(a₂, b₂) then 1 else 0) +
    (if b₁ ∈ VSet T hT rank s(a₂, b₂) then 1 else 0) ≤ 2 := by
  classical
  -- Case 1: different connected components → all 4 indicators are 0
  by_cases hreach : T.Reachable a₁ a₂
  · -- Pick a minimum-length path from `{a₁, b₁}` to `{a₂, b₂}`
    let P : ℕ → Prop := fun d =>
      ∃ u ∈ ({a₁, b₁} : Finset α), ∃ v ∈ ({a₂, b₂} : Finset α),
        ∃ p : T.Walk u v, p.IsPath ∧ p.length = d
    have hexP : ∃ d, P d := by
      obtain ⟨p⟩ := hreach
      exact ⟨p.toPath.val.length, a₁, by simp, a₂, by simp, p.toPath.val, p.toPath.2, rfl⟩
    have hmin_spec := Nat.find_spec hexP
    have hmin_le : ∀ d < Nat.find hexP, ¬ P d := fun d hd => Nat.find_min hexP hd
    generalize Nat.find hexP = d at hmin_spec hmin_le
    obtain ⟨u₀, hu₀_mem, ud, hud_mem, p, hp_path, hp_len⟩ := hmin_spec
    -- Let `v₀` be the other endpoint of `e₁` and `vd` the other endpoint of `e₂`
    have he1 : ∃ v₀, s(a₁, b₁) = s(u₀, v₀) ∧ T.Adj u₀ v₀ ∧ v₀ ∈ ({a₁, b₁} : Finset α) ∧
        ∀ z, z ∈ ({a₁, b₁} : Finset α) ↔ z = u₀ ∨ z = v₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem
      rcases hu₀_mem with rfl | rfl
      · exact ⟨b₁, rfl, h1, by simp, fun z => by simp⟩
      · exact ⟨a₁, Sym2.eq_swap, h1.symm, by simp, fun z => by simp [or_comm]⟩
    have he2 : ∃ vd, s(a₂, b₂) = s(ud, vd) ∧ T.Adj ud vd ∧ vd ∈ ({a₂, b₂} : Finset α) ∧
        ∀ z, z ∈ ({a₂, b₂} : Finset α) ↔ z = ud ∨ z = vd := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hud_mem
      rcases hud_mem with rfl | rfl
      · exact ⟨b₂, rfl, h2, by simp, fun z => by simp⟩
      · exact ⟨a₂, Sym2.eq_swap, h2.symm, by simp, fun z => by simp [or_comm]⟩
    obtain ⟨v₀, he1_eq, h1', hv₀_mem, h1_iff⟩ := he1
    obtain ⟨vd, he2_eq, h2', hvd_mem, h2_iff⟩ := he2
    -- Rewrite the 4-indicator sum in terms of `(u₀, v₀)` and `(ud, vd)`
    have hsum_eq :
        (if a₂ ∈ VSet T hT rank s(a₁, b₁) then 1 else 0) +
        (if b₂ ∈ VSet T hT rank s(a₁, b₁) then 1 else 0) +
        (if a₁ ∈ VSet T hT rank s(a₂, b₂) then 1 else 0) +
        (if b₁ ∈ VSet T hT rank s(a₂, b₂) then 1 else 0) =
        (if ud ∈ VSet T hT rank s(u₀, v₀) then 1 else 0) +
        (if vd ∈ VSet T hT rank s(u₀, v₀) then 1 else 0) +
        (if u₀ ∈ VSet T hT rank s(ud, vd) then 1 else 0) +
        (if v₀ ∈ VSet T hT rank s(ud, vd) then 1 else 0) := by
      rw [he1_eq, he2_eq]
      have h12_1 : (a₁ = u₀ ∧ b₁ = v₀) ∨ (a₁ = v₀ ∧ b₁ = u₀) := Sym2.eq_iff.mp he1_eq
      have h12_2 : (a₂ = ud ∧ b₂ = vd) ∨ (a₂ = vd ∧ b₂ = ud) := Sym2.eq_iff.mp he2_eq
      rcases h12_1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h12_2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [hsum_eq]
    have hlen_zero : ∀ {x y : α} (q : T.Walk x y), q.length = 0 → x = y := by
      intro x y q hq; cases q with | nil => rfl | cons _ _ => simp at hq
    -- Disjointness implies `u₀ ≠ ud`, so `d ≥ 1`
    have hu₀_ne_ud : u₀ ≠ ud := by
      intro heq
      have hm1 : ud ∈ ({a₁, b₁} : Finset α) := heq ▸ hu₀_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hud_mem
      rcases hm1 with rfl | rfl <;> rcases hud_mem with h | h
      · exact ha12 h
      · exact hab12 h
      · exact hba12 h
      · exact hb12 h
    have hv₀_not_sup : v₀ ∉ p.support := by
      intro hmem
      let hdrop := p.dropUntil v₀ hmem
      have hlt : hdrop.length < p.length := by
        have hspec := Walk.take_spec p hmem
        have hlen := congrArg Walk.length hspec
        rw [Walk.length_append] at hlen
        have htake_pos : 0 < (p.takeUntil v₀ hmem).length := by
          by_contra h0
          exact h1'.ne (hlen_zero (p.takeUntil v₀ hmem) (by omega))
        change (p.dropUntil v₀ hmem).length < p.length
        omega
      exact hmin_le hdrop.length (hp_len ▸ hlt)
        ⟨v₀, hv₀_mem, ud, hud_mem, hdrop, hp_path.dropUntil hmem, rfl⟩
    have hvd_not_sup : vd ∉ p.support := by
      intro hmem
      let htake := p.takeUntil vd hmem
      have hlt : htake.length < p.length := by
        have hspec := Walk.take_spec p hmem
        have hlen := congrArg Walk.length hspec
        rw [Walk.length_append] at hlen
        have hdrop_pos : 0 < (p.dropUntil vd hmem).length := by
          by_contra h0
          exact h2'.ne (hlen_zero (p.dropUntil vd hmem) (by omega)).symm
        change (p.takeUntil vd hmem).length < p.length
        omega
      exact hmin_le htake.length (hp_len ▸ hlt)
        ⟨u₀, hu₀_mem, vd, hvd_mem, htake, hp_path.takeUntil hmem, rfl⟩
    -- Extract the first step `u₀ → u₁` (from `p`) and last step `u_{d-1} → ud` (from `p.reverse`)
    cases hp_cons : p with
    | nil => exact absurd rfl hu₀_ne_ud
    | @cons _ u₁ _ hadj_start p_tail =>
      rw [hp_cons] at hp_path hv₀_not_sup hvd_not_sup
      have hu₁_ne_v₀ : u₁ ≠ v₀ := fun h =>
        hv₀_not_sup (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support p_tail))
      have hp_tail_path := (Walk.cons_isPath_iff hadj_start p_tail).mp hp_path
      -- Every vertex of `p_tail` avoids `u₀`, so `ud ∈ comp T u₀ u₁`, hence `vd ∈ comp T u₀ u₁`
      have hud_in_start : ud ∈ comp T u₀ u₁ := by
        have hwalk : ∀ {x y : α} (q : T.Walk x y), u₀ ∉ q.support →
            (T.deleteEdges {s(u₀, u₁)}).Reachable x y := by
          intro x y q
          induction q with
          | nil => intro _; exact Reachable.refl _
          | @cons x' y' z' ha r ih =>
            intro hnot
            rw [Walk.support_cons, List.mem_cons, not_or] at hnot
            have hy' : u₀ ≠ y' := fun h => hnot.2 (h ▸ Walk.start_mem_support r)
            have hne : s(x', y') ≠ s(u₀, u₁) := by
              intro h
              have hm : u₀ ∈ s(x', y') := h ▸ Sym2.mem_mk_left u₀ u₁
              rw [Sym2.mem_iff] at hm
              exact hm.elim hnot.1 hy'
            exact (show (T.deleteEdges {s(u₀, u₁)}).Adj x' y' from
              deleteEdges_adj.mpr ⟨ha, by simp [hne]⟩).reachable.trans (ih hnot.2)
        exact hwalk p_tail hp_tail_path.2
      have hvd_in_start : vd ∈ comp T u₀ u₁ := by
        have hm := mem_insert_comp_of_adj hT hadj_start hud_in_start h2'
        exact hm.resolve_left (fun h => hvd_not_sup (by simp [h]))
      -- Symmetrically, decompose `p.reverse` to get the last neighbor `um` of `ud`
      let prev := (Walk.cons hadj_start p_tail).reverse
      have hprev_path : prev.IsPath := hp_path.reverse
      cases hpr_cons : prev with
      | nil => exact absurd rfl hu₀_ne_ud.symm
      | @cons _ um _ hadj_end pr_tail =>
        rw [hpr_cons] at hprev_path
        have hum_ne_vd : um ≠ vd := by
          intro h
          have : um ∈ (Walk.cons hadj_start p_tail).support := by
            rw [← List.mem_reverse, ← Walk.support_reverse]
            change um ∈ prev.support
            rw [hpr_cons, Walk.support_cons]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support pr_tail)
          exact hvd_not_sup (h ▸ this)
        have hpr_tail_path := (Walk.cons_isPath_iff hadj_end pr_tail).mp hprev_path
        have hu₀_in_end : u₀ ∈ comp T ud um := by
          have hwalk : ∀ {x y : α} (q : T.Walk x y), ud ∉ q.support →
              (T.deleteEdges {s(ud, um)}).Reachable x y := by
            intro x y q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons x' y' z' ha r ih =>
              intro hnot
              rw [Walk.support_cons, List.mem_cons, not_or] at hnot
              have hy' : ud ≠ y' := fun h => hnot.2 (h ▸ Walk.start_mem_support r)
              have hne : s(x', y') ≠ s(ud, um) := by
                intro h
                have hm : ud ∈ s(x', y') := h ▸ Sym2.mem_mk_left ud um
                rw [Sym2.mem_iff] at hm
                exact hm.elim hnot.1 hy'
              exact (show (T.deleteEdges {s(ud, um)}).Adj x' y' from
                deleteEdges_adj.mpr ⟨ha, by simp [hne]⟩).reachable.trans (ih hnot.2)
          exact hwalk pr_tail hpr_tail_path.2
        have hv₀_in_end : v₀ ∈ comp T ud um := by
          have hm := mem_insert_comp_of_adj hT hadj_end hu₀_in_end h1'
          refine hm.resolve_left (fun h => ?_)
          have : ud ∈ (Walk.cons hadj_start p_tail).support := Walk.end_mem_support _
          exact hv₀_not_sup (h ▸ this)
        -- Now the 3-case split!
        by_cases hvd_in : vd ∈ VSet T hT rank s(u₀, v₀)
        · have hrk : rank ud um < rank ud vd :=
            mem_VSet_far_endpoint_imp_rank_lt hT rank s(u₀, v₀) rfl h1' hadj_end h2' hum_ne_vd
              (Or.inr hu₀_in_end) (Or.inr hv₀_in_end) hvd_in
          have hu₀_out : u₀ ∉ VSet T hT rank s(ud, vd) := fun h =>
            disjoint_comp_of_rank_lt hT rank s(ud, vd) rfl h2' hadj_end hrk h hu₀_in_end
          have hv₀_out : v₀ ∉ VSet T hT rank s(ud, vd) := fun h =>
            disjoint_comp_of_rank_lt hT rank s(ud, vd) rfl h2' hadj_end hrk h hv₀_in_end
          simp only [if_neg hu₀_out, if_neg hv₀_out]; split_ifs <;> omega
        · by_cases hv₀_in : v₀ ∈ VSet T hT rank s(ud, vd)
          · have hrk : rank u₀ u₁ < rank u₀ v₀ :=
              mem_VSet_far_endpoint_imp_rank_lt hT rank s(ud, vd) rfl h2' hadj_start h1' hu₁_ne_v₀
                (Or.inr hud_in_start) (Or.inr hvd_in_start) hv₀_in
            have hud_out : ud ∉ VSet T hT rank s(u₀, v₀) := fun h =>
              disjoint_comp_of_rank_lt hT rank s(u₀, v₀) rfl h1' hadj_start hrk h hud_in_start
            have hvd_out : vd ∉ VSet T hT rank s(u₀, v₀) := fun h =>
              disjoint_comp_of_rank_lt hT rank s(u₀, v₀) rfl h1' hadj_start hrk h hvd_in_start
            simp only [if_neg hud_out, if_neg hvd_out]; split_ifs <;> omega
          · simp only [if_neg hvd_in, if_neg hv₀_in]; split_ifs <;> omega
  · -- Different connected components
    have hna2 : a₂ ∉ VSet T hT rank s(a₁, b₁) := fun h =>
      hreach (VSet_subset_reachable hT rank s(a₁, b₁) rfl h1 h)
    have hnb2 : b₂ ∉ VSet T hT rank s(a₁, b₁) := fun h =>
      hreach ((VSet_subset_reachable hT rank s(a₁, b₁) rfl h1 h).trans h2.symm.reachable)
    have hna1 : a₁ ∉ VSet T hT rank s(a₂, b₂) := fun h =>
      hreach (VSet_subset_reachable hT rank s(a₂, b₂) rfl h2 h).symm
    have hnb1 : b₁ ∉ VSet T hT rank s(a₂, b₂) := fun h =>
      hreach (h1.reachable.trans (VSet_subset_reachable hT rank s(a₂, b₂) rfl h2 h).symm)
    simp [hna2, hnb2, hna1, hnb1]

omit [Fintype α] in
/-- Every acyclic graph (forest) admits a proper 2-coloring `c : α → Bool`. -/
private theorem exists_two_coloring_of_isAcyclic {T : SimpleGraph α} (hT : T.IsAcyclic) :
    ∃ c : α → Bool, ∀ u v, T.Adj u v → c u ≠ c v := by
  classical
  -- Pick a representative root in each connected component
  let root : α → α := fun v => (T.connectedComponentMk v).exists_rep.choose
  have hroot_reach : ∀ v, T.Reachable (root v) v := fun v =>
    ConnectedComponent.exact ((T.connectedComponentMk v).exists_rep.choose_spec)
  have hroot_eq : ∀ {u v}, T.Adj u v → root u = root v := fun hadj => by
    dsimp only [root]
    rw [ConnectedComponent.eq.mpr hadj.reachable]
  let pathFromRoot : ∀ v, T.Path (root v) v := fun v => (hroot_reach v).some.toPath
  refine ⟨fun v => decide ((pathFromRoot v).val.length % 2 = 1), fun u v hadj => ?_⟩
  have hr : root u = root v := hroot_eq hadj
  -- Transport `pathFromRoot u` to start at `root v`
  let pu : T.Path (root v) u := ⟨(pathFromRoot u).val.copy hr rfl, by simp [(pathFromRoot u).2]⟩
  let pv : T.Path (root v) v := pathFromRoot v
  have hlen_u : pu.val.length = (pathFromRoot u).val.length := Walk.length_copy (pathFromRoot u).val hr rfl
  have hpar : pv.val.length = pu.val.length + 1 ∨ pu.val.length = pv.val.length + 1 := by
    by_cases hv : v ∈ pu.val.support
    · right
      have hspec := Walk.take_spec pu.val hv
      have htake_eq : (⟨pu.val.takeUntil v hv, pu.2.takeUntil hv⟩ : T.Path (root v) v) = pv :=
        hT.path_unique _ _
      have hdrop_eq : (⟨pu.val.dropUntil v hv, pu.2.dropUntil hv⟩ : T.Path v u) =
          Path.singleton hadj.symm :=
        hT.path_unique _ _
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      have h1 : (pu.val.takeUntil v hv).length = pv.val.length :=
        congrArg (fun p => p.val.length) htake_eq
      have h2 : (pu.val.dropUntil v hv).length = 1 := by
        have := congrArg (fun p => p.val.length) hdrop_eq
        simpa [Path.singleton] using this
      omega
    · left
      let puv : T.Path (root v) v :=
        ⟨pu.val.concat hadj, pu.2.concat hv hadj⟩
      have heq : puv = pv := hT.path_unique _ _
      have := congrArg (fun p => p.val.length) heq
      dsimp only [puv] at this
      rw [Walk.length_concat] at this
      exact this.symm
  intro hceq
  have hmod : (pathFromRoot u).val.length % 2 = 1 ↔ (pathFromRoot v).val.length % 2 = 1 := by
    have := congrArg (fun b => b = true) hceq
    simpa [decide_eq_true_eq] using this
  dsimp only [pv] at hpar
  rw [hlen_u] at hpar
  by_cases h1 : (pathFromRoot u).val.length % 2 = 1
  · have h2 := hmod.mp h1; omega
  · have h2 : (pathFromRoot v).val.length % 2 ≠ 1 := fun h => h1 (hmod.mpr h)
    omega

/-- Winning-subtree potential on a properly 2-colored forest `(T, c)`:
sums `edgeW s(a, μ a)` over all matched vertices `a` in the `false` color class `A`. -/
private noncomputable def forestPhi (T : SimpleGraph α) (hT : T.IsAcyclic) (rank : α → α → ℕ)
    (c : α → Bool) (μ : Matching α) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun x => c x = false),
    if μ.val a ≠ a then edgeW T hT rank s(a, μ.val a) else 0

/-- Every `k`-blocking step (`k ≥ 1`) strictly increases `forestPhi` by at least `1`. -/
private theorem forestPhi_step_lt {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {c : α → Bool} (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    {k : ℕ} (hk : 1 ≤ k) {μ μ' : Matching α}
    (hstep : KBlockingStep T rank k μ μ') :
    forestPhi T hT rank c μ + 1 ≤ forestPhi T hT rank c μ' := by
  obtain ⟨hacc, i, j, ⟨hadj, hneq, hi_imp, hj_imp⟩, hμ'⟩ := hstep
  have hij : i ≠ j := T.ne_of_adj hadj
  -- WLOG `c i = false` and `c j = true`
  wlog hci : c i = false generalizing i j
  · have hcj : c j = false := by
      have hne := hc i j hadj
      cases h1 : c i <;> cases h2 : c j <;> simp_all
    have hneq' : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.2])
    have hsymm : blockingMove μ hij hneq = blockingMove μ hij.symm hneq' := by
      apply Subtype.ext; ext x
      simp only [blockingMove, Function.Involutive.coe_toPerm, blockingMoveFun]
      split_ifs <;> simp_all
    exact this j i hadj.symm hneq' hj_imp hi_imp (hμ'.trans hsymm) hij.symm hcj
  have hcj : c j = true := by
    have hne := hc i j hadj
    cases h2 : c j <;> simp_all
  let A := Finset.univ.filter (fun x => c x = false)
  have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
  have hj_notA : j ∉ A := by simp [A, hcj]
  let f : Matching α → α → ℕ := fun m a =>
    if m.val a ≠ a then edgeW T hT rank s(a, m.val a) else 0
  have hμ'_val : ∀ x, μ'.val x = blockingMoveFun μ i j x := fun x => by
    rw [hμ']; rfl
  have hμ'_i : μ'.val i = j := by rw [hμ'_val, blockingMoveFun, if_pos rfl]
  have hf'_i : f μ' i = edgeW T hT rank s(i, j) := by
    simp only [f, hμ'_i, if_pos hij.symm]
  -- Bounds on old `i`-edge and old `j`-edge
  have hmu : f μ i = 0 ∨ ∃ u', T.Adj i u' ∧ rank i j < rank i u' ∧ f μ i = edgeW T hT rank s(i, u') := by
    by_cases him : μ.val i = i
    · left; simp [f, him]
    · right
      have hadj_i : T.Adj i (μ.val i) := (hacc i).resolve_left him
      exact ⟨μ.val i, hadj_i, by omega, by simp [f, him]⟩
  have hmv : (if μ.val j ≠ j then edgeW T hT rank s(μ.val j, j) else 0) = 0 ∨
      ∃ v', T.Adj j v' ∧ rank j i < rank j v' ∧
        (if μ.val j ≠ j then edgeW T hT rank s(μ.val j, j) else 0) = edgeW T hT rank s(j, v') := by
    by_cases hjm : μ.val j = j
    · left; simp [hjm]
    · right
      have hadj_j : T.Adj j (μ.val j) := (hacc j).resolve_left hjm
      exact ⟨μ.val j, hadj_j, by omega, by simp [hjm, Sym2.eq_swap]⟩
  have hedge := edgeW_ge_step hT rank hadj (f μ i)
    (if μ.val j ≠ j then edgeW T hT rank s(μ.val j, j) else 0) hmu hmv
  -- Compare `∑ a ∈ A, f μ a` and `∑ a ∈ A, f μ' a`
  by_cases hjm : μ.val j = j
  · -- `j` was single: only `i ∈ A` changes!
    have hother : ∀ a ∈ A.erase i, f μ' a = f μ a := by
      intro a ha
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      have haj : a ≠ j := fun h => hj_notA (h ▸ (Finset.mem_erase.mp ha).2)
      have ha_ne_mj : a ≠ μ.val j := by rw [hjm]; exact haj
      have ha_ne_mi : a ≠ μ.val i := by
        intro h
        by_cases him : μ.val i = i
        · exact hai (h.trans him)
        · have hadj_i : T.Adj i (μ.val i) := (hacc i).resolve_left him
          have hcmi : c (μ.val i) = true := by
            have := hc i (μ.val i) hadj_i; cases h2 : c (μ.val i) <;> simp_all
          have hca : c a = false := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [h, hcmi] at hca; cases hca
      have hval : μ'.val a = μ.val a := by
        rw [hμ'_val, blockingMoveFun, if_neg hai, if_neg haj,
          if_neg (by rintro (h | h); exact ha_ne_mi h; exact ha_ne_mj h)]
      simp only [f, hval]
    have hsum1 := Finset.add_sum_erase A (f μ) hiA
    have hsum2 := Finset.add_sum_erase A (f μ') hiA
    have hsum_eq : ∑ a ∈ A.erase i, f μ' a = ∑ a ∈ A.erase i, f μ a :=
      Finset.sum_congr rfl hother
    change ∑ a ∈ A, f μ a + 1 ≤ ∑ a ∈ A, f μ' a
    simp only [hjm, ne_eq, not_true_eq_false, ↓reduceIte] at hedge
    rw [← hsum1, ← hsum2, hsum_eq, hf'_i]
    omega
  · -- `j` was matched to `a' := μ.val j ∈ A \ {i}`: only `i` and `a'` change!
    let a' := μ.val j
    have hadj_j : T.Adj j a' := (hacc j).resolve_left hjm
    have hca' : c a' = false := by
      have := hc j a' hadj_j; cases h2 : c a' <;> simp_all
    have ha'A : a' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca'⟩
    have ha'_ne_i : a' ≠ i := fun h => hneq (by rw [← h, μ.2])
    have ha'_ne_j : a' ≠ j := fun h => hjm h
    have ha'_mem_erase : a' ∈ A.erase i := Finset.mem_erase.mpr ⟨ha'_ne_i, ha'A⟩
    have hμ_a' : μ.val a' = j := μ.2 j
    have hf_a' : f μ a' = edgeW T hT rank s(a', j) := by
      simp only [f, hμ_a', if_pos ha'_ne_j.symm]
    have hμ'_a' : μ'.val a' = a' := by
      rw [hμ'_val, blockingMoveFun, if_neg ha'_ne_i, if_neg ha'_ne_j, if_pos (Or.inr rfl)]
    have hf'_a' : f μ' a' = 0 := by simp [f, hμ'_a']
    have hother : ∀ a ∈ (A.erase i).erase a', f μ' a = f μ a := by
      intro a ha
      have haa' : a ≠ a' := (Finset.mem_erase.mp ha).1
      have ha1 := (Finset.mem_erase.mp ha).2
      have hai : a ≠ i := (Finset.mem_erase.mp ha1).1
      have haA : a ∈ A := (Finset.mem_erase.mp ha1).2
      have haj : a ≠ j := fun h => hj_notA (h ▸ haA)
      have ha_ne_mi : a ≠ μ.val i := by
        intro h
        by_cases him : μ.val i = i
        · exact hai (h.trans him)
        · have hadj_i : T.Adj i (μ.val i) := (hacc i).resolve_left him
          have hcmi : c (μ.val i) = true := by
            have := hc i (μ.val i) hadj_i; cases h2 : c (μ.val i) <;> simp_all
          have hca : c a = false := (Finset.mem_filter.mp haA).2
          rw [h, hcmi] at hca; cases hca
      have hval : μ'.val a = μ.val a := by
        rw [hμ'_val, blockingMoveFun, if_neg hai, if_neg haj,
          if_neg (by rintro (h | h); exact ha_ne_mi h; exact haa' h)]
      simp only [f, hval]
    have hsum1 := Finset.add_sum_erase A (f μ) hiA
    have hsum1' := Finset.add_sum_erase (A.erase i) (f μ) ha'_mem_erase
    have hsum2 := Finset.add_sum_erase A (f μ') hiA
    have hsum2' := Finset.add_sum_erase (A.erase i) (f μ') ha'_mem_erase
    have hsum_eq : ∑ a ∈ (A.erase i).erase a', f μ' a = ∑ a ∈ (A.erase i).erase a', f μ a :=
      Finset.sum_congr rfl hother
    change ∑ a ∈ A, f μ a + 1 ≤ ∑ a ∈ A, f μ' a
    simp only [hjm, ne_eq, not_false_eq_true, ↓reduceIte] at hedge
    change 1 + f μ i + edgeW T hT rank s(a', j) ≤ edgeW T hT rank s(i, j) at hedge
    rw [← hsum1, ← hsum1', ← hsum2, ← hsum2', hsum_eq, hf'_i, hf'_a', hf_a']
    omega

/-- Sharp upper bound: for every acceptable matching `μ` on a properly 2-colored forest `(T, c)`
with color classes `A` and `B`, `forestPhi T hT rank c μ ≤ A.card * B.card`. -/
private theorem forestPhi_le_mul {T : SimpleGraph α} (hT : T.IsAcyclic) (rank : α → α → ℕ)
    {c : α → Bool} (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    {μ : Matching α} (hacc : IsAcceptable T μ) :
    forestPhi T hT rank c μ ≤
      (Finset.univ.filter (fun x => c x = false)).card *
      (Finset.univ.filter (fun x => c x = true)).card := by
  classical
  let A := Finset.univ.filter (fun x => c x = false)
  let B := Finset.univ.filter (fun x => c x = true)
  let MA := A.filter (fun a => μ.val a ≠ a)
  let UA := A.filter (fun a => μ.val a = a)
  let MB := MA.image μ.val
  let UB := B \ MB
  have hMA_UA : MA.card + UA.card = A.card := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun a => μ.val a ≠ a)
    simpa [MA, UA] using this
  have hMB_card : MB.card = MA.card := Finset.card_image_of_injective MA μ.1.injective
  have hMB_sub_B : MB ⊆ B := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have haA := (Finset.mem_filter.mp ha).1
    have hane := (Finset.mem_filter.mp ha).2
    have hca : c a = false := (Finset.mem_filter.mp haA).2
    have hadj : T.Adj a (μ.val a) := (hacc a).resolve_left hane
    have hcma : c (μ.val a) = true := by
      have := hc a (μ.val a) hadj; cases h : c (μ.val a) <;> simp_all
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcma⟩
  have hMB_UB : MA.card + UB.card = B.card := by
    rw [← hMB_card, Finset.card_sdiff, Finset.inter_eq_left.mpr hMB_sub_B]
    have hle := Finset.card_le_card hMB_sub_B
    omega
  -- Rewrite `forestPhi` as a sum over `MA`
  have hphi_eq : forestPhi T hT rank c μ = ∑ a ∈ MA, edgeW T hT rank s(a, μ.val a) := by
    unfold forestPhi
    rw [← Finset.sum_filter]
  -- Partition `Finset.univ` into `UA`, `UB`, `MA`, `MB` (4 pairwise disjoint pieces)
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    rw [h1] at h2; cases h2
  have hdisj_MA_UA : Disjoint MA UA := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj_MB_UB : Disjoint MB UB := Finset.disjoint_sdiff
  have hA_eq : A = MA ∪ UA := by
    ext x; simp only [Finset.mem_union, MA, UA, Finset.mem_filter]
    by_cases h : μ.val x = x <;> simp [h]
  have hB_eq : B = MB ∪ UB := (Finset.union_sdiff_of_subset hMB_sub_B).symm
  have huniv_eq : (Finset.univ : Finset α) = A ∪ B := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, A, B, Finset.mem_filter, true_and, true_iff]
    cases c x <;> simp
  -- Decompose `|VSet s(a, μ a)|` across `(UA, UB, MA, MB)`
  have hS_decomp : ∀ S : Finset α,
      S.card = (S ∩ UA).card + (S ∩ UB).card + (S ∩ MA).card + (S ∩ MB).card := by
    intro S
    have h1 : S = (S ∩ A) ∪ (S ∩ B) := by
      rw [← Finset.inter_union_distrib_left, ← huniv_eq, Finset.inter_univ]
    have h2 : S ∩ A = (S ∩ MA) ∪ (S ∩ UA) := by
      rw [← Finset.inter_union_distrib_left, ← hA_eq]
    have h3 : S ∩ B = (S ∩ MB) ∪ (S ∩ UB) := by
      rw [← Finset.inter_union_distrib_left, ← hB_eq]
    have hd1 : Disjoint (S ∩ A) (S ∩ B) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_AB)
    have hd2 : Disjoint (S ∩ MA) (S ∩ UA) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_MA_UA)
    have hd3 : Disjoint (S ∩ MB) (S ∩ UB) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_MB_UB)
    have hc1 := congrArg Finset.card h1
    rw [Finset.card_union_of_disjoint hd1, h2, Finset.card_union_of_disjoint hd2,
      h3, Finset.card_union_of_disjoint hd3] at hc1
    omega
  -- For each `a ∈ MA`, express `edgeW s(a, μ a)`
  let ind : α → α → ℕ := fun a a' =>
    (if a' ∈ VSet T hT rank s(a, μ.val a) then 1 else 0) +
    (if μ.val a' ∈ VSet T hT rank s(a, μ.val a) then 1 else 0)
  have hedge_le : ∀ a ∈ MA,
      edgeW T hT rank s(a, μ.val a) ≤
        UA.card + UB.card + 1 + ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0 := by
    intro a ha
    have hane : μ.val a ≠ a := (Finset.mem_filter.mp ha).2
    have hadj : T.Adj a (μ.val a) := (hacc a).resolve_left hane
    let S := VSet T hT rank s(a, μ.val a)
    have hde := hS_decomp S
    have hUA_le : (S ∩ UA).card ≤ UA.card := Finset.card_le_card Finset.inter_subset_right
    have hUB_le : (S ∩ UB).card ≤ UB.card := Finset.card_le_card Finset.inter_subset_right
    have hMA_sum : (S ∩ MA).card = ∑ a' ∈ MA, if a' ∈ S then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    have hMB_sum : (S ∩ MB).card = ∑ a' ∈ MA, if μ.val a' ∈ S then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
        Finset.sum_image (fun x _ y _ h => μ.1.injective h)]
    have hboth : (S ∩ MA).card + (S ∩ MB).card = ∑ a' ∈ MA, ind a a' := by
      rw [hMA_sum, hMB_sum, ← Finset.sum_add_distrib]
    have hdiag : ind a a = 2 := by
      have h1 : a ∈ S := mem_VSet_left hT rank s(a, μ.val a) rfl hadj
      have h2 : μ.val a ∈ S := mem_VSet_right hT rank hadj
      simp [ind, S, h1, h2]
    have hsplit : ∑ a' ∈ MA, ind a a' = ind a a + ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0 := by
      rw [← Finset.add_sum_erase MA (ind a) ha]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    unfold edgeW
    change S.card - 1 ≤ _
    omega
  -- Sum over `a ∈ MA`
  have hsum_le : forestPhi T hT rank c μ ≤
      MA.card * (UA.card + UB.card + 1) +
        ∑ a ∈ MA, ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0 := by
    rw [hphi_eq]
    calc ∑ a ∈ MA, edgeW T hT rank s(a, μ.val a)
        ≤ ∑ a ∈ MA, (UA.card + UB.card + 1 + ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0) :=
          Finset.sum_le_sum hedge_le
      _ = MA.card * (UA.card + UB.card + 1) +
          ∑ a ∈ MA, ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  -- Bound the double off-diagonal sum by `MA.card * (MA.card - 1)` using `four_indicators_le_two`
  let K := ∑ a ∈ MA, ∑ a' ∈ MA, if a' ≠ a then ind a a' else 0
  have h2K_le : 2 * K ≤ 2 * (MA.card * (MA.card - 1)) := by
    have hcomm : K = ∑ a ∈ MA, ∑ a' ∈ MA, if a' ≠ a then ind a' a else 0 := by
      dsimp only [K]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      by_cases h : a' = a <;> simp [h, Ne.symm]
    have h2K : 2 * K = ∑ a ∈ MA, ∑ a' ∈ MA, if a' ≠ a then ind a a' + ind a' a else 0 := by
      rw [two_mul]
      conv_rhs =>
        arg 2; ext a; rw [show (∑ a' ∈ MA, if a' ≠ a then ind a a' + ind a' a else 0) =
          (∑ a' ∈ MA, if a' ≠ a then ind a a' else 0) +
          (∑ a' ∈ MA, if a' ≠ a then ind a' a else 0) by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a' _ => by split_ifs <;> omega]
      rw [Finset.sum_add_distrib, ← hcomm]
    rw [h2K]
    calc ∑ a ∈ MA, ∑ a' ∈ MA, (if a' ≠ a then ind a a' + ind a' a else 0)
        ≤ ∑ a ∈ MA, ∑ a' ∈ MA, (if a' ≠ a then 2 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => ?_
          split_ifs with hne
          · have hadj_a : T.Adj a (μ.val a) := (hacc a).resolve_left (Finset.mem_filter.mp ha).2
            have hadj_a' : T.Adj a' (μ.val a') := (hacc a').resolve_left (Finset.mem_filter.mp ha').2
            have hca : c a = false := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have hca' : c a' = false := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2
            have hcma : c (μ.val a) = true := by
              have hne_c := hc a (μ.val a) hadj_a
              cases h : c (μ.val a)
              · exact absurd (hca.trans h.symm) hne_c
              · rfl
            have hcma' : c (μ.val a') = true := by
              have hne_c := hc a' (μ.val a') hadj_a'
              cases h : c (μ.val a')
              · exact absurd (hca'.trans h.symm) hne_c
              · rfl
            have h12 : a ≠ a' := Ne.symm hne
            have h12b : a ≠ μ.val a' := fun h => by rw [h, hcma'] at hca; cases hca
            have h21b : μ.val a ≠ a' := fun h => by rw [h, hca'] at hcma; cases hcma
            have hbb : μ.val a ≠ μ.val a' := fun h => h12 (μ.1.injective h)
            have h4 := four_indicators_le_two hT rank hadj_a hadj_a' h12 h12b h21b hbb
            dsimp only [ind]; omega
          · exact le_rfl
      _ = 2 * (MA.card * (MA.card - 1)) := by
          have hinner : ∀ a ∈ MA, (∑ a' ∈ MA, if a' ≠ a then (2 : ℕ) else 0) = 2 * (MA.card - 1) := by
            intro a ha
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 1
            have : MA.filter (fun a' => a' ≠ a) = MA.erase a := by
              ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
            rw [this, Finset.card_erase_of_mem ha]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
          rw [mul_left_comm]
  have hK_le : K ≤ MA.card * (MA.card - 1) := by omega
  -- Combine `r * (uA + uB + 1) + r * (r - 1) ≤ (r + uA) * (r + uB) = A.card * B.card`
  rw [← hMA_UA, ← hMB_UB]
  have hrr : MA.card + MA.card * (MA.card - 1) = MA.card * MA.card := by
    cases hrc : MA.card with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      rw [this, Nat.mul_succ]; omega
  have halg : MA.card * (UA.card + UB.card + 1) + MA.card * (MA.card - 1) ≤
      (MA.card + UA.card) * (MA.card + UB.card) := by
    have h1 : MA.card * (UA.card + UB.card + 1) + MA.card * (MA.card - 1) =
        MA.card * UA.card + MA.card * UB.card + MA.card * MA.card := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have h2 : (MA.card + UA.card) * (MA.card + UB.card) =
        MA.card * MA.card + MA.card * UB.card + UA.card * MA.card + UA.card * UB.card := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : UA.card * MA.card = MA.card * UA.card := Nat.mul_comm _ _
    omega
  exact le_trans hsum_le (le_trans (Nat.add_le_add_left hK_le _) halg)

/-- **Theorem 2, Part 1 (Bipartition Bound):**
For every finite acyclic graph (forest) `T` with a proper 2-coloring `c : α → Bool`
(color classes `A = {x | c x = false}` and `B = {x | c x = true}`), every preference function
`rank` (not even needing strictness!), and every `k ≥ 1`, every `k`-dynamics has length at most
`|A| * |B|`. -/
theorem strongConvergesIn_of_isAcyclic_bipartition (T : SimpleGraph α) (hT : T.IsAcyclic)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (c : α → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v) :
    StrongConvergesIn T rank k
      ((Finset.univ.filter (fun x => c x = false)).card *
       (Finset.univ.filter (fun x => c x = true)).card) := by
  intro h σ hσ
  -- By induction on `t : ℕ`, `forestPhi (σ 0) + t ≤ forestPhi (σ t)`
  have hmono : ∀ (t : ℕ) (ht : t ≤ h),
      forestPhi T hT rank c (σ ⟨0, Nat.zero_lt_succ h⟩) + t ≤
        forestPhi T hT rank c (σ ⟨t, Nat.lt_succ_of_le ht⟩) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      have hprev : forestPhi T hT rank c (σ ⟨0, Nat.zero_lt_succ h⟩) + t ≤
          forestPhi T hT rank c (σ (⟨t, by omega⟩ : Fin h).castSucc) := ih (by omega)
      have hstep := forestPhi_step_lt hT rank hc hk (hσ.2 ⟨t, by omega⟩)
      exact le_trans (by omega) hstep
  have hacc_last : IsAcceptable T (σ ⟨h, Nat.lt_succ_self h⟩) := by
    cases h with
    | zero => exact hσ.1
    | succ h' =>
      obtain ⟨hacc_prev, i, j, ⟨hadj, hneq, _, _⟩, hμ'⟩ := hσ.2 ⟨h', Nat.lt_succ_self h'⟩
      intro x
      have hsucc : (⟨h' + 1, Nat.lt_succ_self (h' + 1)⟩ : Fin (h' + 1 + 1)) =
          (⟨h', Nat.lt_succ_self h'⟩ : Fin (h' + 1)).succ := rfl
      rw [hsucc, hμ']
      change blockingMoveFun _ i j x = x ∨ T.Adj x (blockingMoveFun _ i j x)
      unfold blockingMoveFun
      split_ifs with hxi hxj hxp
      · right; subst hxi; exact hadj
      · right; subst hxj; exact hadj.symm
      · left; rfl
      · exact hacc_prev x
  have hlo := hmono h le_rfl
  have hhi := forestPhi_le_mul hT rank hc hacc_last
  omega

/-- **Theorem 2, Part 1 (Exact `⌊n^2 / 4⌋` Upper Bound on Forests):**
For every finite acyclic graph (forest) `T` on `n = Fintype.card α` vertices, every preference
function `rank`, and every `k ≥ 1`, every `k`-dynamics has length at most `n ^ 2 / 4`. -/
theorem strongConvergesIn_of_isAcyclic (T : SimpleGraph α) (hT : T.IsAcyclic)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    StrongConvergesIn T rank k ((Fintype.card α) ^ 2 / 4) := by
  obtain ⟨c, hc⟩ := exists_two_coloring_of_isAcyclic hT
  have hbip := strongConvergesIn_of_isAcyclic_bipartition T hT rank hk c hc
  intro h σ hσ
  have hle := hbip h σ hσ
  let a := (Finset.univ.filter (fun x : α => c x = false)).card
  let b := (Finset.univ.filter (fun x : α => c x = true)).card
  have hab : a + b = Fintype.card α := by
    have hcard := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset α)) (p := fun x => c x = false)
    have htrue : (Finset.univ.filter (fun x : α => ¬ c x = false)) =
        Finset.univ.filter (fun x : α => c x = true) := by
      ext x; cases c x <;> simp
    rw [htrue, Finset.card_univ] at hcard
    exact hcard
  have h4ab : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have hsq : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
    by_cases hleab : a ≤ b
    · obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      rw [hsq, hd]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
      omega
    · obtain ⟨d, hd⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
      rw [hsq, hd]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
      omega
  rw [hab] at h4ab
  have hdiv : a * b ≤ (Fintype.card α) ^ 2 / 4 := by
    have := Nat.div_le_div_right (c := 4) h4ab
    rwa [Nat.mul_div_right _ (by omega)] at this
  exact le_trans hle hdiv

end ForestUpperBound

end Roommates.Convergence.ForestLength
