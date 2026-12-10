import Convergence.FragmentGenCore

/-!
# Soundness of Generalized Fragments via the Floor-Set Invariant

Constructs the almost-stable start matching `guardedStartMatching` for any guarded co-singleton
fragment (and the single-pair-broken start for any strict fragment) on an arbitrary 2-colored
graph `(G, c, p)`, shows its floor set satisfies `IsFloorSet`, and derives `¬ KReachable` via
`not_kReachable_of_isFloorSet`.
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section SoundnessHelpers

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
/-- Helper: in a `1`-stable matching `μ`, if `u` strictly prefers neighbor `v` to `μ u`,
then `v` is matched and strictly prefers `μ v` to `u`. -/
theorem stable_partner_beats {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} (hμ : IsKStable G p.rank 1 μ)
    {u v : α} (hadj : G.Adj u v) (hru : p.rank u v < p.rank u (μ.val u)) :
    μ.val v ≠ v ∧ p.rank v (μ.val v) < p.rank v u := by
  have hne : μ.val u ≠ v := fun h => by rw [h] at hru; exact lt_irrefl _ hru
  have hle : p.rank v (μ.val v) ≤ p.rank v u := by
    by_contra hgt; push_neg at hgt
    exact hμ.2 u v ⟨hadj, hne, by omega, by omega⟩
  have hmv_ne : μ.val v ≠ v := by
    intro hfix; rw [hfix] at hle
    have := p.rank_lt_self hadj.symm; omega
  have hadj_v : G.Adj v (μ.val v) := (hμ.1 v).resolve_left hmv_ne
  have hne_vu : μ.val v ≠ u := fun h => hne (by rw [← h, μ.2 v])
  have hrne : p.rank v (μ.val v) ≠ p.rank v u :=
    fun h => hne_vu (p.rank_inj v (μ.val v) u hadj_v hadj.symm h)
  exact ⟨hmv_ne, by omega⟩

omit [DecidableEq α] in
/-- Helper: in a `1`-stable matching `μ`, no two single vertices are adjacent. -/
theorem stable_not_adj_single {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} (hμ : IsKStable G p.rank 1 μ)
    {u v : α} (hadj : G.Adj u v) (hu : μ.val u = u) (hv : μ.val v = v) : False := by
  have h1 := p.rank_lt_self hadj
  have h2 := p.rank_lt_self hadj.symm
  have hne : μ.val u ≠ v := by rw [hu]; exact G.ne_of_adj hadj
  exact hμ.2 u v ⟨hadj, hne, by rw [hu]; omega, by rw [hv]; omega⟩

/-- Raw involution underlying the almost-stable start matching for a guarded fragment:
breaks `(fStar, wStar)` and pairs `fStar` with `uW` (or single if `uW = fStar`) and `wStar`
with `uF` (or single if `uF = wStar`), leaving all other pairs of `μ` untouched. -/
def guardedStartFun (μ : Matching α) (fStar wStar uF uW : α) (x : α) : α :=
  if x = fStar then uW
  else if x = uW then fStar
  else if x = wStar then uF
  else if x = uF then wStar
  else μ.val x

omit [DecidableEq α] in
/-- Disjointness of the four distinguished vertices in `IsGuardedFragment`. -/
theorem IsGuardedFragment.distinct_quad {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    fStar ≠ wStar ∧ uF ≠ fStar ∧ uW ≠ wStar ∧ uF ≠ uW := by
  have hcf := mem_firms.mp hG.fStar_firm
  have hcw := mem_workers.mp hG.wStar_worker
  have hfw : fStar ≠ wStar := fun h => by rw [h, hcw] at hcf; exact Bool.noConfusion hcf
  have huf_f : uF ≠ fStar := by
    rcases hG.uF_guard with rfl | ⟨_, hfix, _⟩
    · exact hfw.symm
    · intro h; rw [h, hG.matched] at hfix; exact hfw hfix.symm
  have huw_w : uW ≠ wStar := by
    rcases hG.uW_guard with rfl | ⟨_, hfix, _⟩
    · exact hfw
    · intro h; rw [h] at hfix
      have hmw : μ.val wStar = fStar := by rw [← hG.matched, μ.2 fStar]
      rw [hmw] at hfix; exact hfw hfix
  have huf_uw : uF ≠ uW := by
    rcases hG.uF_guard with rfl | ⟨h1, _, _⟩
    · exact huw_w.symm
    · rcases hG.uW_guard with rfl | ⟨h2, _, _⟩
      · exact huf_f
      · intro h; have a := mem_firms.mp h1; have b := mem_workers.mp h2; rw [h, b] at a
        exact Bool.noConfusion a
  exact ⟨hfw, huf_f, huw_w, huf_uw⟩

theorem guardedStartFun_involutive {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    Function.Involutive (guardedStartFun μ fStar wStar uF uW) := by
  have ⟨hfw, huf_f, huw_w, huf_uw⟩ := hG.distinct_quad
  have hmw : μ.val wStar = fStar := by rw [← hG.matched, μ.2 fStar]
  intro x
  unfold guardedStartFun
  by_cases hxf : x = fStar
  · rw [hxf]; by_cases huw : uW = fStar <;> simp [huw]
  by_cases hxuw : x = uW
  · rw [hxuw] at hxf ⊢; simp [hxf]
  by_cases hxw : x = wStar
  · rw [hxw]
    by_cases huf : uF = wStar
    · simp [hfw.symm, huw_w.symm, huf]
    · simp [hfw.symm, huw_w.symm, huf_f, huf_uw]
  by_cases hxuf : x = uF
  · rw [hxuf] at hxf hxuw hxw ⊢; simp [hxf, hxuw, hxw, hfw.symm, huw_w.symm]
  · have hmf : μ.val x ≠ fStar := fun h => hxw (μ.val.injective (h.trans hmw.symm))
    have hmwa : μ.val x ≠ wStar := fun h => hxf (μ.val.injective (h.trans hG.matched.symm))
    have hmuw : μ.val x ≠ uW := by
      rcases hG.uW_guard with rfl | ⟨_, hfix, _⟩
      · exact hmf
      · intro h; exact hxuw (μ.val.injective (h.trans hfix.symm))
    have hmuf : μ.val x ≠ uF := by
      rcases hG.uF_guard with rfl | ⟨_, hfix, _⟩
      · exact hmwa
      · intro h; exact hxuf (μ.val.injective (h.trans hfix.symm))
    simp [hxf, hxuw, hxw, hxuf, hmf, hmwa, hmuw, hmuf, μ.2 x]

/-- The almost-stable start matching `λ = μ^{fStar ← uW, wStar ← uF}`. -/
def guardedStartMatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) : Matching α :=
  ⟨(guardedStartFun_involutive hG).toPerm _, guardedStartFun_involutive hG⟩

theorem guardedStartMatching_isAcceptable {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    IsAcceptable G (guardedStartMatching hG) := by
  intro x
  show guardedStartFun μ fStar wStar uF uW x = x ∨ G.Adj x (guardedStartFun μ fStar wStar uF uW x)
  unfold guardedStartFun
  by_cases hxf : x = fStar
  · subst hxf; simp only [↓reduceIte]
    rcases hG.uW_guard with rfl | ⟨_, _, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr hadj
  by_cases hxuw : x = uW
  · subst hxuw; simp only [hxf, ↓reduceIte]
    rcases hG.uW_guard with h | ⟨_, _, hadj⟩
    · exact absurd h hxf
    · exact Or.inr hadj.symm
  by_cases hxw : x = wStar
  · subst hxw; simp only [hxf, hxuw, ↓reduceIte]
    rcases hG.uF_guard with rfl | ⟨_, _, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr hadj.symm
  by_cases hxuf : x = uF
  · subst hxuf; simp only [hxf, hxuw, hxw, ↓reduceIte]
    rcases hG.uF_guard with h | ⟨_, _, hadj⟩
    · exact absurd h hxw
    · exact Or.inr hadj
  · simp only [hxf, hxuw, hxw, hxuf, ↓reduceIte]
    exact hG.stable.1 x

theorem guardedStartMatching_not_stable {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    ¬ IsKStable G p.rank 1 (guardedStartMatching hG) := by
  intro hst
  have ⟨hfw, _, huw_w, _⟩ := hG.distinct_quad
  have hadj_fw : G.Adj fStar wStar := by
    have := (hG.stable.1 fStar).resolve_left (by rw [hG.matched]; exact hfw.symm)
    rwa [hG.matched] at this
  have hval_f : (guardedStartMatching hG).val fStar = uW := by
    show guardedStartFun μ fStar wStar uF uW fStar = uW; simp [guardedStartFun]
  have hval_w : (guardedStartMatching hG).val wStar = uF := by
    show guardedStartFun μ fStar wStar uF uW wStar = uF
    simp [guardedStartFun, hfw.symm, huw_w.symm]
  have hrf : p.rank fStar wStar < p.rank fStar uW := by
    rcases hG.uW_guard with rfl | ⟨_, hfix, hadj⟩
    · exact p.rank_lt_self hadj_fw
    · have hlt := p.rank_lt_self hadj.symm
      have hne_u : μ.val uW ≠ fStar := by rw [hfix]; exact G.ne_of_adj hadj.symm
      have hle : p.rank fStar wStar ≤ p.rank fStar uW := by
        by_contra hgt; push_neg at hgt
        exact hG.stable.2 uW fStar ⟨hadj.symm, hne_u, by rw [hfix]; omega, by rw [hG.matched]; omega⟩
      have hrne : p.rank fStar wStar ≠ p.rank fStar uW :=
        fun h => huw_w.symm (p.rank_inj fStar wStar uW hadj_fw hadj h)
      omega
  have hrw : p.rank wStar fStar < p.rank wStar uF := by
    have hmw : μ.val wStar = fStar := by rw [← hG.matched, μ.2 fStar]
    rcases hG.uF_guard with rfl | ⟨_, hfix, hadj⟩
    · exact p.rank_lt_self hadj_fw.symm
    · have hlt := p.rank_lt_self hadj
      have hne_u : μ.val uF ≠ wStar := by rw [hfix]; exact G.ne_of_adj hadj
      have hle : p.rank wStar fStar ≤ p.rank wStar uF := by
        by_contra hgt; push_neg at hgt
        exact hG.stable.2 uF wStar ⟨hadj, hne_u, by rw [hfix]; omega, by rw [hmw]; omega⟩
      have hrne : p.rank wStar fStar ≠ p.rank wStar uF :=
        fun h => hG.distinct_quad.2.1.symm (p.rank_inj wStar fStar uF hadj_fw.symm hadj.symm h)
      omega
  exact hst.2 fStar wStar ⟨hadj_fw, by rw [hval_f]; exact huw_w, by rw [hval_f]; omega, by rw [hval_w]; omega⟩

/-- The canonical floor set `S` of `guardedStartMatching hG`: all matched vertices of `μ`
outside `{fStar, wStar}`, plus `fStar` when `uW ≠ fStar`, plus `wStar` when `uF ≠ wStar`. -/
def guardedFloorSet (μ : Matching α) (fStar wStar uF uW : α) : Finset α :=
  Finset.univ.filter fun x =>
    (x ≠ fStar ∧ x ≠ wStar ∧ μ.val x ≠ x) ∨
    (x = fStar ∧ uW ≠ fStar) ∨
    (x = wStar ∧ uF ≠ wStar)

theorem guardedStart_apply_other {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW)
    {x : α} (hxf : x ≠ fStar) (hxw : x ≠ wStar) (hmx : μ.val x ≠ x) :
    (guardedStartMatching hG).val x = μ.val x := by
  have hxuw : x ≠ uW := by
    rcases hG.uW_guard with rfl | ⟨_, hfix, _⟩
    · exact hxf
    · intro h; subst h; exact hmx hfix
  have hxuf : x ≠ uF := by
    rcases hG.uF_guard with rfl | ⟨_, hfix, _⟩
    · exact hxw
    · intro h; subst h; exact hmx hfix
  show guardedStartFun μ fStar wStar uF uW x = μ.val x
  simp [guardedStartFun, hxf, hxuw, hxw, hxuf]

/-- Helper: in `guardedStartMatching hG`, if `u` is matched in `μ` outside `{fStar, wStar}` and
strictly prefers neighbor `v` to `μ u`, then `v` lies in `guardedFloorSet` and strictly prefers
its `guardedStartMatching` partner to `u`. -/
private theorem guardedFloor_beats {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW)
    {u v : α} (huf : u ≠ fStar) (huw : u ≠ wStar) (hmu : μ.val u ≠ u)
    (hadj : G.Adj u v) (hlt : p.rank u v < p.rank u (μ.val u)) :
    v ∈ guardedFloorSet μ fStar wStar uF uW ∧
      p.rank v ((guardedStartMatching hG).val v) < p.rank v u := by
  have ⟨hfw, _, huw_w, _⟩ := hG.distinct_quad
  have ⟨hmv, hrv⟩ := stable_partner_beats hG.stable hadj hlt
  by_cases hvf : v = fStar
  · rw [hvf] at hadj hlt ⊢
    have huW : u ∈ workers c := by
      have hne := hc u fStar hadj
      have hcf := mem_firms.mp hG.fStar_firm
      exact mem_workers.mpr (by cases h : c u <;> simp_all)
    have ⟨huw_ne, hrf⟩ := hG.worker_guarded u huW hmu huw hadj.symm hlt
    have hmem : fStar ∈ guardedFloorSet μ fStar wStar uF uW := by
      simp [guardedFloorSet, huw_ne]
    have hval : (guardedStartMatching hG).val fStar = uW := by
      show guardedStartFun μ fStar wStar uF uW fStar = uW; simp [guardedStartFun]
    exact ⟨hmem, by rw [hval]; exact hrf⟩
  by_cases hvw : v = wStar
  · rw [hvw] at hadj hlt ⊢
    have huF : u ∈ firms c := by
      have hne := hc u wStar hadj
      have hcw := mem_workers.mp hG.wStar_worker
      exact mem_firms.mpr (by cases h : c u <;> simp_all)
    have ⟨huf_ne, hrw⟩ := hG.firm_guarded u huF hmu huf hadj hlt
    have hmem : wStar ∈ guardedFloorSet μ fStar wStar uF uW := by
      simp [guardedFloorSet, huf_ne]
    have hval : (guardedStartMatching hG).val wStar = uF := by
      show guardedStartFun μ fStar wStar uF uW wStar = uF
      simp [guardedStartFun, hfw.symm, huw_w.symm]
    exact ⟨hmem, by rw [hval]; exact hrw⟩
  · have hmem : v ∈ guardedFloorSet μ fStar wStar uF uW := by
      simp [guardedFloorSet, hvf, hvw, hmv]
    rw [guardedStart_apply_other hG hvf hvw hmv]
    exact ⟨hmem, hrv⟩

/-- The canonical floor set of `guardedStartMatching hG` satisfies `IsFloorSet` on any
2-colored graph `G` (complete or incomplete, arbitrary degrees and side sizes). -/
theorem isFloorSet_guardedStart {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    IsFloorSet G p (guardedFloorSet μ fStar wStar uF uW) (guardedStartMatching hG) := by
  have ⟨hfw, huf_f, huw_w, _⟩ := hG.distinct_quad
  have hmw : μ.val wStar = fStar := by rw [← hG.matched, μ.2 fStar]
  have hval_f : (guardedStartMatching hG).val fStar = uW := by
    show guardedStartFun μ fStar wStar uF uW fStar = uW; simp [guardedStartFun]
  have hval_w : (guardedStartMatching hG).val wStar = uF := by
    show guardedStartFun μ fStar wStar uF uW wStar = uF
    simp [guardedStartFun, hfw.symm, huw_w.symm]
  constructor
  · intro u hu
    simp only [guardedFloorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨huf, huw, hmu⟩ | ⟨rfl, huw⟩ | ⟨rfl, huf⟩
    · rw [guardedStart_apply_other hG huf huw hmu]; exact hmu
    · rw [hval_f]; exact huw
    · rw [hval_w]; exact huf
  · intro u hu v hadj hle
    simp only [guardedFloorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨huf, huw, hmu⟩ | ⟨hu_eq, huw_ne⟩ | ⟨hu_eq, huf_ne⟩
    · rw [guardedStart_apply_other hG huf huw hmu] at hle
      by_cases hv : v = μ.val u
      · right
        intro w hadj_vw hlt_vw
        have hmu_v : μ.val v = u := by rw [hv, μ.2 u]
        have hvf : v ≠ fStar := fun h => huw (by rw [← hmu_v, h, hG.matched])
        have hvw : v ≠ wStar := fun h => huf (by rw [← hmu_v, h, hmw])
        have hmv : μ.val v ≠ v := by rw [hmu_v]; exact fun h => hmu (hv.symm.trans h.symm)
        have hlt_v : p.rank v w < p.rank v (μ.val v) := by rwa [hmu_v]
        have ⟨hwS, hrw⟩ := guardedFloor_beats hc hG hvf hvw hmv hadj_vw hlt_v
        exact ⟨hwS, le_of_lt hrw⟩
      · left
        have hadj_u : G.Adj u (μ.val u) := (hG.stable.1 u).resolve_left hmu
        have hrne : p.rank u v ≠ p.rank u (μ.val u) :=
          fun h => hv (p.rank_inj u v (μ.val u) hadj hadj_u h)
        exact guardedFloor_beats hc hG huf huw hmu hadj (by omega)
    · rw [hu_eq, hval_f] at hle
      rw [hu_eq] at hadj
      have hvW : v ∈ workers c := by
        have hne := hc fStar v hadj; have hcf := mem_firms.mp hG.fStar_firm
        exact mem_workers.mpr (by cases h : c v <;> simp_all)
      by_cases hv_in : v ≠ wStar ∧ μ.val v ≠ v
      · left
        have hvf : v ≠ fStar := G.ne_of_adj hadj.symm
        have hmem : v ∈ guardedFloorSet μ fStar wStar uF uW := by
          simp [guardedFloorSet, hvf, hv_in.1, hv_in.2]
        rw [guardedStart_apply_other hG hvf hv_in.1 hv_in.2, hu_eq]
        have hge : p.rank v (μ.val v) ≤ p.rank v fStar := by
          by_contra hlt; push_neg at hlt
          have := (hG.worker_guarded v hvW hv_in.2 hv_in.1 hadj hlt).2; omega
        have hadj_v : G.Adj v (μ.val v) := (hG.stable.1 v).resolve_left hv_in.2
        have hne_vf : μ.val v ≠ fStar := fun h => hv_in.1 (by rw [← hG.matched, ← h, μ.2 v])
        have hrne : p.rank v (μ.val v) ≠ p.rank v fStar :=
          fun h => hne_vf (p.rank_inj v (μ.val v) fStar hadj_v hadj.symm h)
        exact ⟨hmem, by omega⟩
      · right
        intro w hadj_vw hlt_vw
        rw [hu_eq] at hlt_vw
        have hwf : w ≠ fStar := fun h => by rw [h] at hlt_vw; exact lt_irrefl _ hlt_vw
        have hww : w ≠ wStar := by
          have hne := hc v w hadj_vw; have hcw := mem_workers.mp hvW
          have hcw2 := mem_workers.mp hG.wStar_worker
          intro h; rw [h, hcw2, hcw] at hne; exact hne rfl
        have hlt_v : p.rank v w < p.rank v (μ.val v) := by
          by_cases hvw : v = wStar
          · rw [hvw, hmw]; rwa [hvw] at hlt_vw
          · have hvfix : μ.val v = v := by tauto
            rw [hvfix]; exact p.rank_lt_self hadj_vw
        have ⟨hmw_ne, hrw⟩ := stable_partner_beats hG.stable hadj_vw hlt_v
        have hmem : w ∈ guardedFloorSet μ fStar wStar uF uW := by
          simp [guardedFloorSet, hwf, hww, hmw_ne]
        rw [guardedStart_apply_other hG hwf hww hmw_ne]
        exact ⟨hmem, le_of_lt hrw⟩
    · rw [hu_eq, hval_w] at hle
      rw [hu_eq] at hadj
      have hvF : v ∈ firms c := by
        have hne := hc wStar v hadj; have hcw := mem_workers.mp hG.wStar_worker
        exact mem_firms.mpr (by cases h : c v <;> simp_all)
      by_cases hv_in : v ≠ fStar ∧ μ.val v ≠ v
      · left
        have hvw : v ≠ wStar := G.ne_of_adj hadj.symm
        have hmem : v ∈ guardedFloorSet μ fStar wStar uF uW := by
          simp [guardedFloorSet, hv_in.1, hvw, hv_in.2]
        rw [guardedStart_apply_other hG hv_in.1 hvw hv_in.2, hu_eq]
        have hge : p.rank v (μ.val v) ≤ p.rank v wStar := by
          by_contra hlt; push_neg at hlt
          have := (hG.firm_guarded v hvF hv_in.2 hv_in.1 hadj.symm hlt).2; omega
        have hadj_v : G.Adj v (μ.val v) := (hG.stable.1 v).resolve_left hv_in.2
        have hne_vw : μ.val v ≠ wStar := fun h => hv_in.1 (μ.val.injective (h.trans hG.matched.symm))
        have hrne : p.rank v (μ.val v) ≠ p.rank v wStar :=
          fun h => hne_vw (p.rank_inj v (μ.val v) wStar hadj_v hadj.symm h)
        exact ⟨hmem, by omega⟩
      · right
        intro w hadj_vw hlt_vw
        rw [hu_eq] at hlt_vw
        have hww : w ≠ wStar := fun h => by rw [h] at hlt_vw; exact lt_irrefl _ hlt_vw
        have hwf : w ≠ fStar := by
          have hne := hc v w hadj_vw; have hcf := mem_firms.mp hvF
          have hcf2 := mem_firms.mp hG.fStar_firm
          intro h; rw [h, hcf2, hcf] at hne; exact hne rfl
        have hlt_v : p.rank v w < p.rank v (μ.val v) := by
          by_cases hvf : v = fStar
          · rw [hvf, hG.matched]; rwa [hvf] at hlt_vw
          · have hvfix : μ.val v = v := by tauto
            rw [hvfix]; exact p.rank_lt_self hadj_vw
        have ⟨hmw_ne, hrw⟩ := stable_partner_beats hG.stable hadj_vw hlt_v
        have hmem : w ∈ guardedFloorSet μ fStar wStar uF uW := by
          simp [guardedFloorSet, hwf, hww, hmw_ne]
        rw [guardedStart_apply_other hG hwf hww hmw_ne]
        exact ⟨hmem, le_of_lt hrw⟩
/-- Soundness of a guarded co-singleton fragment via `not_kReachable_of_isFloorSet`:
any `1`-stable matching `μ₂` disagreeing with `μ` on some matched firm `f ≠ fStar` is not
`1`-reachable from `guardedStartMatching hG`. -/
theorem not_kReachable_of_guardedFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ μ₂ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW)
    (hμ₂ : IsKStable G p.rank 1 μ₂)
    {f : α} (hf : f ∈ firms c) (hmf : μ.val f ≠ f) (hfn : f ≠ fStar) (hdiff : μ₂.val f ≠ μ.val f) :
    ¬ KReachable G p.rank 1 (guardedStartMatching hG) μ₂ := by
  have hfw : f ≠ wStar := fun h => by
    have a := mem_firms.mp hf; have b := mem_workers.mp hG.wStar_worker; rw [h, b] at a
    exact Bool.noConfusion a
  have hFloor := isFloorSet_guardedStart hc hG
  refine not_kReachable_of_isFloorSet hFloor ?_
  by_cases hlt : p.rank f (μ.val f) < p.rank f (μ₂.val f)
  · refine ⟨f, by simp [guardedFloorSet, hfn, hfw, hmf], ?_⟩
    rwa [guardedStart_apply_other hG hfn hfw hmf]
  · push_neg at hlt
    have hadj_f : G.Adj f (μ.val f) := (hG.stable.1 f).resolve_left hmf
    have hlt_self : p.rank f (μ₂.val f) < p.rank f f := lt_of_le_of_lt hlt (p.rank_lt_self hadj_f)
    have hmf2 : μ₂.val f ≠ f := fun h => by rw [h] at hlt_self; exact lt_irrefl _ hlt_self
    have hadj2 : G.Adj f (μ₂.val f) := (hμ₂.1 f).resolve_left hmf2
    have hrne : p.rank f (μ₂.val f) ≠ p.rank f (μ.val f) :=
      fun h => hdiff (p.rank_inj f (μ₂.val f) (μ.val f) hadj2 hadj_f h)
    have ⟨hwS, hrw⟩ := guardedFloor_beats hc hG hfn hfw hmf hadj2 (by omega)
    exact ⟨μ₂.val f, hwS, by rwa [μ₂.2 f]⟩

/-- Break a single matched pair `(f₀, μ f₀)` of `μ`, leaving both endpoints single. -/
def breakPairFun (μ : Matching α) (f₀ : α) (x : α) : α :=
  if x = f₀ ∨ x = μ.val f₀ then x else μ.val x

omit [Fintype α] in
theorem breakPairFun_involutive (μ : Matching α) (f₀ : α) :
    Function.Involutive (breakPairFun μ f₀) := by
  intro x; unfold breakPairFun
  by_cases hx : x = f₀ ∨ x = μ.val f₀
  · simp [hx]
  · push_neg at hx
    have h1 : μ.val x ≠ f₀ := fun h => hx.2 (by rw [← h, μ.2 x])
    have h2 : μ.val x ≠ μ.val f₀ := fun h => hx.1 (μ.val.injective h)
    simp [hx.1, hx.2, h1, h2, μ.2 x]

def breakPairMatching (μ : Matching α) (f₀ : α) : Matching α :=
  ⟨(breakPairFun_involutive μ f₀).toPerm _, breakPairFun_involutive μ f₀⟩

/-- Any `1`-stable matching `μ` inducing a strict fragment `(F', W')` has `F' ∪ W'` as a
floor set for `breakPairMatching μ f₀` (for any outside matched firm `f₀`), hence cannot reach
any `1`-stable `μ'` disagreeing with `μ` on `F' ∪ W'`. -/
theorem not_kReachable_of_strictFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {F' W' : Finset α} {μ μ' : Matching α}
    (hS : IsStrictFragmentInducedBy G c p F' W' μ) (hμ' : IsKStable G p.rank 1 μ')
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hmf₀ : μ.val f₀ ≠ f₀) (hf₀_out : f₀ ∉ F')
    (hdiff : ∃ x ∈ F' ∪ W', μ'.val x ≠ μ.val x) :
    IsAcceptable G (breakPairMatching μ f₀) ∧
    ¬ IsKStable G p.rank 1 (breakPairMatching μ f₀) ∧
    ¬ KReachable G p.rank 1 (breakPairMatching μ f₀) μ' := by
  set M₀ := breakPairMatching μ f₀
  have hval : ∀ x, M₀.val x = if x = f₀ ∨ x = μ.val f₀ then x else μ.val x := fun _ => rfl
  have hdisj : ∀ x ∈ F' ∪ W', x ≠ f₀ ∧ x ≠ μ.val f₀ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxf | hxw
    · refine ⟨fun h => hf₀_out (h ▸ hxf), fun h => ?_⟩
      have hadj := (hS.stable.1 f₀).resolve_left hmf₀
      have hcol := hc f₀ (μ.val f₀) hadj
      have a := mem_firms.mp hf₀; have b := mem_firms.mp (hS.sub_firms hxf)
      rw [← h, b, a] at hcol; exact hcol rfl
    · refine ⟨fun h => ?_, fun h => hf₀_out (by
        have := hS.maps_workers x hxw; rwa [h, μ.2 f₀] at this)⟩
      have a := mem_workers.mp (hS.sub_workers hxw); have b := mem_firms.mp hf₀
      rw [h, b] at a; exact Bool.noConfusion a
  have hM₀_on : ∀ x ∈ F' ∪ W', M₀.val x = μ.val x := by
    intro x hx; have ⟨h1, h2⟩ := hdisj x hx; simp [hval, h1, h2]
  have hacc : IsAcceptable G M₀ := by
    intro x; rw [hval x]; split_ifs
    · exact Or.inl rfl
    · exact hS.stable.1 x
  have hnst : ¬ IsKStable G p.rank 1 M₀ := by
    intro hst
    have hadj := (hS.stable.1 f₀).resolve_left hmf₀
    have h1 := p.rank_lt_self hadj
    have h2 := p.rank_lt_self hadj.symm
    have hmf : M₀.val f₀ = f₀ := by simp [hval]
    have hmw : M₀.val (μ.val f₀) = μ.val f₀ := by simp [hval]
    exact hst.2 f₀ (μ.val f₀) ⟨hadj, by rw [hmf]; exact hmf₀.symm,
      by rw [hmf]; omega, by rw [hmw]; omega⟩
  have hmem_partner : ∀ x ∈ F' ∪ W', μ.val x ∈ F' ∪ W' ∧ μ.val x ≠ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxf | hxw
    · have hw := hS.maps_firms x hxf
      refine ⟨Finset.mem_union_right _ hw, fun h => ?_⟩
      have a := mem_firms.mp (hS.sub_firms hxf); have b := mem_workers.mp (hS.sub_workers hw)
      rw [h, a] at b; exact Bool.noConfusion b
    · have hf := hS.maps_workers x hxw
      refine ⟨Finset.mem_union_left _ hf, fun h => ?_⟩
      have a := mem_workers.mp (hS.sub_workers hxw); have b := mem_firms.mp (hS.sub_firms hf)
      rw [h, a] at b; exact Bool.noConfusion b
  have hbeats : ∀ u ∈ F' ∪ W', ∀ v, G.Adj u v → p.rank u v < p.rank u (μ.val u) →
      v ∈ F' ∪ W' ∧ p.rank v (M₀.val v) < p.rank v u := by
    intro u hu v hadj hlt
    have hv_in : v ∈ F' ∪ W' := by
      rcases Finset.mem_union.mp hu with huf | huw
      · have hvW : v ∈ workers c := by
          have hne := hc u v hadj; have a := mem_firms.mp (hS.sub_firms huf)
          exact mem_workers.mpr (by cases h : c v <;> simp_all)
        by_contra hnot
        have := hS.firm_dom u huf v hvW hadj (fun h => hnot (Finset.mem_union_right _ h)); omega
      · have hvF : v ∈ firms c := by
          have hne := hc u v hadj; have a := mem_workers.mp (hS.sub_workers huw)
          exact mem_firms.mpr (by cases h : c v <;> simp_all)
        by_contra hnot
        have := hS.worker_dom u huw v hvF hadj (fun h => hnot (Finset.mem_union_left _ h)); omega
    have ⟨_, hrv⟩ := stable_partner_beats hS.stable hadj hlt
    exact ⟨hv_in, by rw [hM₀_on v hv_in]; exact hrv⟩
  have hFloor : IsFloorSet G p (F' ∪ W') M₀ := by
    constructor
    · intro u hu; rw [hM₀_on u hu]; exact (hmem_partner u hu).2
    · intro u hu v hadj hle
      rw [hM₀_on u hu] at hle
      by_cases hv : v = μ.val u
      · right; intro w hadj_vw hlt_vw
        have hvS := (hmem_partner u hu).1; rw [← hv] at hvS
        have hmu_v : μ.val v = u := by rw [hv, μ.2 u]
        have hlt_v : p.rank v w < p.rank v (μ.val v) := by rwa [hmu_v]
        have ⟨hwS, hrw⟩ := hbeats v hvS w hadj_vw hlt_v
        exact ⟨hwS, le_of_lt hrw⟩
      · left
        have hadj_u := (hS.stable.1 u).resolve_left (hmem_partner u hu).2
        have hrne : p.rank u v ≠ p.rank u (μ.val u) :=
          fun h => hv (p.rank_inj u v (μ.val u) hadj hadj_u h)
        exact hbeats u hu v hadj (by omega)
  refine ⟨hacc, hnst, not_kReachable_of_isFloorSet hFloor ?_⟩
  rcases hdiff with ⟨x, hx, hne⟩
  by_cases hlt : p.rank x (μ.val x) < p.rank x (μ'.val x)
  · exact ⟨x, hx, by rw [hM₀_on x hx]; exact hlt⟩
  · push_neg at hlt
    have hadj_x := (hS.stable.1 x).resolve_left (hmem_partner x hx).2
    have hlt_s : p.rank x (μ'.val x) < p.rank x x := lt_of_le_of_lt hlt (p.rank_lt_self hadj_x)
    have hmx' : μ'.val x ≠ x := fun h => by rw [h] at hlt_s; exact lt_irrefl _ hlt_s
    have hadj' := (hμ'.1 x).resolve_left hmx'
    have hrne : p.rank x (μ'.val x) ≠ p.rank x (μ.val x) :=
      fun h => hne (p.rank_inj x (μ'.val x) (μ.val x) hadj' hadj_x h)
    have ⟨hvS, hrv⟩ := hbeats x hx (μ'.val x) hadj' (by omega)
    exact ⟨μ'.val x, hvS, by rwa [μ'.2 x]⟩

/-- Soundness theorem: on any 2-colored graph `(G, c, p)` (arbitrary degrees and
side sizes, complete or incomplete lists), if `HasGeneralizedFragment G c p` holds, then
there exist an acceptable unstable matching `M₀` and a `1`-stable matching `μ₂` with
`¬ KReachable G p.rank 1 M₀ μ₂`. -/
theorem not_any_of_hasGeneralizedFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} (hGen : HasGeneralizedFragment G c p) :
    ∃ M₀ μ₂ : Matching α,
      IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ := by
  rcases hGen with ⟨F', W', ⟨μ, hS⟩, hnt⟩ | ⟨μ, μ₂, fStar, wStar, uF, uW, hG, hμ₂, f₀, hf₀, hmf₀, hfn, hdiff⟩
  · rcases hS.proper_matched with ⟨f₀, hf₀, hmf₀, hf₀_out⟩
    have hex : ∃ μ' : Matching α, IsKStable G p.rank 1 μ' ∧ ∃ x ∈ F' ∪ W', μ'.val x ≠ μ.val x := by
      by_contra hall; push_neg at hall
      apply hnt
      intro μ₁ μ₂ h1 h2
      constructor
      · intro f hf
        have a := hall μ₁ h1 f (Finset.mem_union_left _ hf)
        have b := hall μ₂ h2 f (Finset.mem_union_left _ hf)
        exact a.trans b.symm
      · intro w hw
        have a := hall μ₁ h1 w (Finset.mem_union_right _ hw)
        have b := hall μ₂ h2 w (Finset.mem_union_right _ hw)
        exact a.trans b.symm
    rcases hex with ⟨μ', hμ', hdiff⟩
    have ⟨hacc, hnst, hnr⟩ := not_kReachable_of_strictFragment hc hS hμ' hf₀ hmf₀ hf₀_out hdiff
    exact ⟨breakPairMatching μ f₀, μ', hacc, hnst, hμ', hnr⟩
  · exact ⟨guardedStartMatching hG, μ₂,
      guardedStartMatching_isAcceptable hG,
      guardedStartMatching_not_stable hG,
      hμ₂,
      not_kReachable_of_guardedFragment hc hG hμ₂ hf₀ hmf₀ hfn hdiff⟩

end SoundnessHelpers

end Roommates.Convergence.FragmentGen
