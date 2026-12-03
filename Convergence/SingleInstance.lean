import Convergence.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact Single-Instance Characterization & Decidability of Strong Convergence (Theorem 5)

For a **single concrete instance** `(G, p, k)` (a finite graph `G`, a strict preference profile
`p : GraphProfile G`, and a per-agent threshold vector `k : α → ℕ` with `∀ v, 1 ≤ k v`), we define
the directed **active-jump graph** `activeJumpRel G p.rank k` on edges `Sym2 α`:
* An edge `e = s(u, v)` is **active** (`IsActiveEdge G p.rank k e`) iff `G.Adj u v`,
  `p.rank u v + k u ≤ G.degree u + 1`, and `p.rank v u + k v ≤ G.degree v + 1`.
* There is a directed jump `activeJumpRel G p.rank k e₁ e₂` (`e₁ ≺ e₂`) iff both `e₁` and `e₂` are
  active and share an endpoint `x` (`e₁ = s(x, y₁)`, `e₂ = s(x, y₂)`) with
  `p.rank x y₂ + k x ≤ p.rank x y₁`.

This theorem is strictly stronger than Theorem 1 of `Convergence/StrongChar.lean`: Theorem 1
(both scalar and vector) follows from it in a few lines, since any simple active ring has
`2 * k x ≤ G.degree x` at every pivot vertex, and conversely any simple cycle in `H_k(G)`
admits an active-jump cycle.

## Main results
1. `vecStrongConverges_iff_activeJumpAcyclic`:
   `VecStrongConverges G p.rank k ↔ ActiveJumpAcyclic G p.rank k`.
2. `vecStrongConvergesFromEmpty_iff_activeJumpAcyclic`:
   `VecStrongConvergesFromEmpty G p.rank k ↔ ActiveJumpAcyclic G p.rank k`.
3. `vecStrongConverges_iff_vecStrongConvergesFromEmpty`:
   For **every single instance** `(G, p, k)`, strong convergence from all acceptable matchings is
   equivalent to strong convergence from `emptyMatching`.
4. `vecStrongConvergesIn_of_activeJumpAcyclic_bound`:
   Quantitative dynamic-weight convergence bound `(Fintype.card α / 2) * maxDynW` whenever
   `ActiveJumpAcyclic G p.rank k` holds.
5. `checkStrongConverges_iff_vecStrongConverges`:
   The criterion `ActiveJumpAcyclic` can be decided in `O(|E| · Δ)` steps by a standard cycle test
   on a digraph with at most `|E|` vertices (not formalized); `checkStrongConverges` is a
   computable Boolean function with a Lean proof that it is correct; it is a specification, not an
   efficient algorithm.

## Prior work note
For `k = 1`, the relation `activeJumpRel` coincides with the digraph `P(G)` of Abraham, Levavi,
Manlove and O'Malley (*Internet Mathematics* 5(4):493–515, 2008, Proposition 1.1); that acyclic
preferences give convergence of blocking-pair dynamics is known (Lebedev, Mathieu, Viennot, Gai,
Reynier and de Montgolfier, `arXiv:cs/0612108`, Section 5, Theorem 1 and Corollary 1; also
Ackermann, Goldberg, Mirrokni, Röglin and Vöcking, EC 2008 / *SIAM J. Comput.* 40(1):91–106,
2011); the converse for `k = 1` is a short corollary. What has no earlier result found is the
extension to `k ≥ 2` and thresholds per agent `k : α → ℕ`.
-/

namespace Roommates.Convergence.SingleInstance

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Active edges and the active-jump relation -/

/-- An edge `e = s(u, v)` is **active** for `(G, rank, k)` if both endpoints prefer each other over
being unmatched by at least their respective thresholds `k u` and `k v`. -/
def IsActiveEdge (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ) (k : α → ℕ)
    (e : Sym2 α) : Prop :=
  ∃ u v : α, e = s(u, v) ∧ G.Adj u v ∧
    rank u v + k u ≤ G.degree u + 1 ∧ rank v u + k v ≤ G.degree v + 1

/-- Directed active-jump relation `e₁ ≺ e₂`: both edges are active and share an endpoint `x` that
improves by at least `k x` when switching from `e₁` to `e₂`. -/
def activeJumpRel (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ) (k : α → ℕ)
    (e₁ e₂ : Sym2 α) : Prop :=
  IsActiveEdge G rank k e₁ ∧ IsActiveEdge G rank k e₂ ∧
  ∃ x y₁ y₂ : α, e₁ = s(x, y₁) ∧ e₂ = s(x, y₂) ∧ rank x y₂ + k x ≤ rank x y₁

/-- Acyclicity of the directed active-jump graph `activeJumpRel G rank k`. -/
def ActiveJumpAcyclic (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ) (k : α → ℕ) :
    Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → Sym2 α),
    ¬ (∀ i : Fin m, activeJumpRel G rank k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))

omit [DecidableEq α] in
theorem isActiveEdge_symm {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ} {k : α → ℕ}
    {u v : α} (h : IsActiveEdge G rank k s(u, v)) :
    G.Adj u v ∧ rank u v + k u ≤ G.degree u + 1 ∧ rank v u + k v ≤ G.degree v + 1 := by
  obtain ⟨a, b, heq, hab, ha, hb⟩ := h
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hab, ha, hb⟩
  · exact ⟨hab.symm, hb, ha⟩

theorem isActiveEdge_of_vecKBlockingPair {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ : Matching α} (hacc : IsAcceptable G μ)
    {u v : α} (hb : IsVecKBlockingPair G p.rank k μ u v) :
    IsActiveEdge G p.rank k s(u, v) := by
  have hle_u : p.rank u (μ.val u) ≤ G.degree u + 1 := by
    by_cases hfix : μ.val u = u
    · rw [hfix, p.rank_self]
    · have := p.rank_le u (μ.val u) ((hacc u).resolve_left hfix); omega
  have hle_v : p.rank v (μ.val v) ≤ G.degree v + 1 := by
    by_cases hfix : μ.val v = v
    · rw [hfix, p.rank_self]
    · have := p.rank_le v (μ.val v) ((hacc v).resolve_left hfix); omega
  exact ⟨u, v, rfl, hb.1, by have := hb.2.2.1; omega, by have := hb.2.2.2; omega⟩

omit [DecidableEq α] in
theorem activeJumpRel_irrefl {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ}
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) (e : Sym2 α) :
    ¬ activeJumpRel G rank k e e := by
  rintro ⟨_, _, x, y₁, y₂, h1, h2, hlt⟩
  have heq : s(x, y₁) = s(x, y₂) := h1.symm.trans h2
  rw [Sym2.eq_iff] at heq
  have hy : y₁ = y₂ := by rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hy
  have := hk x; omega

/-! ### 2. Necessity: a cycle in `activeJumpRel` yields an infinite dynamics from `emptyMatching` -/

/-- Single-edge matching pairing only `a` and `b`. -/
def singleEdgeMatching (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x => Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private theorem singleEdgeMatching_acceptable {G : SimpleGraph α} {a b : α} (hab : G.Adj a b) :
    IsAcceptable G (singleEdgeMatching a b) := by
  intro x
  change Equiv.swap a b x = x ∨ G.Adj x (Equiv.swap a b x)
  by_cases hxa : x = a
  · subst hxa; right; rw [Equiv.swap_apply_left]; exact hab
  · by_cases hxb : x = b
    · subst hxb; right; rw [Equiv.swap_apply_right]; exact hab.symm
    · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

omit [DecidableEq α] in
/-- Any cycle in `activeJumpRel` contains a simple active ring of length `m ≥ 3` with pairwise
distinct vertices `x : Fin m → α`. -/
theorem exists_simple_active_ring_of_cycle {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hcyc : ¬ ActiveJumpAcyclic G p.rank k) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (x : Fin m → α),
      Function.Injective x ∧
      (∀ i : Fin m, G.Adj (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin m,
        let prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        let next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        p.rank (x i) (x next) + k (x i) ≤ p.rank (x i) (x prev) ∧
        p.rank (x i) (x prev) + k (x i) ≤ G.degree (x i) + 1 ∧
        p.rank (x i) (x next) + k (x i) ≤ G.degree (x i) + 1) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : 0 < m, ∃ c : Fin m → Sym2 α,
      ∀ i : Fin m, activeJumpRel G p.rank k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    unfold ActiveJumpAcyclic at hcyc; push_neg at hcyc
    obtain ⟨m, hm, c, hc⟩ := hcyc; exact ⟨m, hm, c, hc⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  obtain ⟨hm_pos, c, hc⟩ := hm_spec
  have hmin : ∀ m' < m, ¬ (∃ hm' : 0 < m', ∃ c' : Fin m' → Sym2 α,
      ∀ i : Fin m', activeJumpRel G p.rank k (c' i) (c' ⟨(i.val + 1) % m', Nat.mod_lt _ hm'⟩)) :=
    fun m' hlt => Nat.find_min hex hlt
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have h0 := hc ⟨0, hm_pos⟩
    have heq : (⟨(0 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
      Fin.ext (by simp [hm1])
    rw [heq] at h0
    exact activeJumpRel_irrefl hk _ h0
  have hm_ne2 : m ≠ 2 := by
    intro hm2
    have h0 := hc ⟨0, hm_pos⟩
    have h1 := hc ⟨1, by omega⟩
    have hmod0 : (⟨(0 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [hm2])
    have hmod1 : (⟨(1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
      Fin.ext (by simp [hm2])
    rw [hmod0] at h0; rw [hmod1] at h1
    obtain ⟨ha0, ha1, x0, y01, y02, he0a, he0b, hlt0⟩ := h0
    obtain ⟨_, _, x1, y11, y12, he1a, he1b, hlt1⟩ := h1
    have hne_c : c ⟨0, hm_pos⟩ ≠ c ⟨1, by omega⟩ := fun h => by
      rw [h] at he0a
      have heq : s(x0, y01) = s(x0, y02) := he0a.symm.trans he0b
      rw [Sym2.eq_iff] at heq
      have hy : y01 = y02 := by rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      subst hy; have := hk x0; omega
    have hpair0 : s(x0, y01) = s(x1, y12) := he0a.symm.trans he1b
    have hpair1 : s(x0, y02) = s(x1, y11) := he0b.symm.trans he1a
    have hne0 : x0 ≠ y01 := (isActiveEdge_symm (he0a ▸ ha0)).1.ne
    have hne1 : x0 ≠ y02 := (isActiveEdge_symm (he0b ▸ ha1)).1.ne
    have hy_ne : y01 ≠ y02 := fun h => hne_c (he0a.trans (h ▸ he0b.symm))
    rw [Sym2.eq_iff] at hpair0 hpair1
    rcases hpair0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hpair1 with ⟨_, rfl⟩ | ⟨_, hbad⟩
      · have := hk x0; omega
      · exact hne1 hbad.symm
    · rcases hpair1 with ⟨hbad, _⟩ | ⟨rfl, hbad⟩
      · exact hne0 hbad
      · exact hy_ne hbad.symm
  have hm3 : 3 ≤ m := by omega
  have hstep_ex : ∀ i : Fin m, ∃ x y₁ y₂ : α,
      c i = s(x, y₁) ∧ c (nxt i) = s(x, y₂) ∧ p.rank x y₂ + k x ≤ p.rank x y₁ :=
    fun i => (hc i).2.2
  let x : Fin m → α := fun i => Classical.choose (hstep_ex i)
  let y₁ : Fin m → α := fun i => Classical.choose (Classical.choose_spec (hstep_ex i))
  let y₂ : Fin m → α := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep_ex i)))
  have hspec : ∀ i : Fin m, c i = s(x i, y₁ i) ∧ c (nxt i) = s(x i, y₂ i) ∧
      p.rank (x i) (y₂ i) + k (x i) ≤ p.rank (x i) (y₁ i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep_ex i)))
  have hx_inj : Function.Injective x := by
    intro a b hab
    by_contra hne
    wlog hlt : a.val < b.val generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have ha := hspec a; have hb := hspec b
    rw [hab] at ha
    have hsum : p.rank (x b) (y₂ a) + k (x b) ≤ p.rank (x b) (y₁ b) ∨
        p.rank (x b) (y₂ b) + k (x b) ≤ p.rank (x b) (y₁ a) := by
      have h1 := ha.2.2; have h2 := hb.2.2; omega
    rcases hsum with hcmp | hcmp
    · have hcut : activeJumpRel G p.rank k (c b) (c (nxt a)) :=
        ⟨(hc b).1, (hc a).2.1, x b, y₁ b, y₂ a, hb.1, ha.2.1, hcmp⟩
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by have := b.isLt; omega
      refine hmin d hd_lt ⟨hd_pos, fun i => c ⟨(a.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
      intro i
      have hi := i.isLt
      by_cases hlast : i.val + 1 = d
      · have hmod1 : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have h1 : (a.val + 1 + i.val) % m = b.val := by
          have : a.val + 1 + i.val = b.val := by omega
          rw [this, Nat.mod_eq_of_lt b.isLt]
        have h2 : (a.val + 1 + 0) % m = (a.val + 1) % m := by simp
        simpa [hmod1, h1, h2, nxt] using hcut
      · have hmod1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hc ⟨(a.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩
        have hidx : ((a.val + 1 + i.val) % m + 1) % m = (a.val + 1 + (i.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hstep' : activeJumpRel G p.rank k (c ⟨(a.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩)
            (c ⟨((a.val + 1 + i.val) % m + 1) % m, Nat.mod_lt _ hm_pos⟩) := hstep
        simpa [hmod1, hidx] using hstep'
    · have hcut : activeJumpRel G p.rank k (c a) (c (nxt b)) :=
        ⟨(hc a).1, (hc b).2.1, x b, y₁ a, y₂ b, ha.1, hb.2.1, hcmp⟩
      let d := m - (b.val - a.val)
      have hd_pos : 0 < d := by have := b.isLt; omega
      have hd_lt : d < m := by omega
      refine hmin d hd_lt ⟨hd_pos, fun i => c ⟨(b.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
      intro i
      have hi := i.isLt
      by_cases hlast : i.val + 1 = d
      · have hmod1 : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have h1 : (b.val + 1 + i.val) % m = a.val := by
          have : b.val + 1 + i.val = a.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        have h2 : (b.val + 1 + 0) % m = (b.val + 1) % m := by simp
        simpa [hmod1, h1, h2, nxt] using hcut
      · have hmod1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hc ⟨(b.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩
        have hidx : ((b.val + 1 + i.val) % m + 1) % m = (b.val + 1 + (i.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hstep' : activeJumpRel G p.rank k (c ⟨(b.val + 1 + i.val) % m, Nat.mod_lt _ hm_pos⟩)
            (c ⟨((b.val + 1 + i.val) % m + 1) % m, Nat.mod_lt _ hm_pos⟩) := hstep
        simpa [hmod1, hidx] using hstep'
  have hy2_eq : ∀ i : Fin m, y₂ i = x (nxt i) := by
    intro i
    have heq : s(x i, y₂ i) = s(x (nxt i), y₁ (nxt i)) := (hspec i).2.1.symm.trans (hspec (nxt i)).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, _⟩ | ⟨_, hy⟩
    · exfalso
      have hfin := congrArg Fin.val (hx_inj hx)
      dsimp [nxt] at hfin
      have := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hfin; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · exact hy
  have hy1_eq : ∀ i : Fin m, y₁ i = x ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro i
    let prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
    have hnprev : nxt prev = i := by
      apply Fin.ext; dsimp [nxt, prev]
      have hilt := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      · have hmod : (i.val + m - 1) % m = i.val - 1 := by
          have heq : i.val + m - 1 = (i.val - 1) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hilt]
    have heq : s(x i, y₁ i) = s(x prev, x i) := by
      have h1 := (hspec prev).2.1
      rw [hnprev, hy2_eq prev, hnprev] at h1
      exact (hspec i).1.symm.trans h1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, _⟩ | ⟨_, hy⟩
    · exfalso
      have hfin := congrArg Fin.val (hx_inj hx)
      dsimp [prev] at hfin
      have := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0] at hfin; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hfin; omega
      · have heq' : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · exact hy
  refine ⟨m, hm3, x, hx_inj, ?_, ?_⟩
  · intro i
    have hact := (hc i).2.1
    rw [(hspec i).2.1, hy2_eq i] at hact
    exact (isActiveEdge_symm hact).1
  · intro i
    have hprev := hy1_eq i
    have hnext := hy2_eq i
    have hact1 := (hc i).1
    have hact2 := (hc i).2.1
    rw [(hspec i).1, hprev] at hact1
    rw [(hspec i).2.1, hnext] at hact2
    have hstep := (hspec i).2.2
    rw [hprev, hnext] at hstep
    exact ⟨hstep, (isActiveEdge_symm hact1).2.1, (isActiveEdge_symm hact2).2.1⟩

/-- **Necessity**: if `activeJumpRel G p.rank k` has a cycle, then `VecStrongConvergesFromEmpty`
(and hence `VecStrongConverges`) fails for `(G, p, k)` via an explicit periodic dynamics from
`emptyMatching`. -/
theorem not_vecStrongConvergesFromEmpty_of_not_activeJumpAcyclic
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ}
    (hk : ∀ v, 1 ≤ k v) (hcyc : ¬ ActiveJumpAcyclic G p.rank k) :
    ¬ VecStrongConvergesFromEmpty G p.rank k := by
  obtain ⟨m, hm3, x, hx_inj, hadj, hring⟩ := exists_simple_active_ring_of_cycle p hk hcyc
  intro hstrong
  let idx : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt _ (by omega)⟩
  let seq : ℕ → Matching α := fun t =>
    match t with
    | 0 => emptyMatching α
    | t + 1 => singleEdgeMatching (x (idx t)) (x (idx (t + 1)))
  have hsteps : ∀ t, VecKBlockingStep G p.rank k (seq t) (seq (t + 1)) := by
    intro t
    cases t with
    | zero =>
      refine ⟨fun _ => Or.inl rfl, x (idx 0), x (idx 1), ?_, ?_⟩
      · have h01 : idx 1 = ⟨((idx 0).val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp [idx])
        have hadj0 := hadj (idx 0); rw [← h01] at hadj0
        have hr0 := hring (idx 0); rw [← h01] at hr0
        have hr1 := hring (idx 1)
        have hprev1 : (⟨((idx 1).val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx 0 := by
          apply Fin.ext; dsimp [idx]
          rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
          have : 1 + m - 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [hprev1] at hr1
        refine ⟨hadj0, ?_, ?_, ?_⟩
        · change x (idx 0) ≠ x (idx 1); exact hadj0.ne
        · change p.rank (x (idx 0)) (x (idx 1)) + k (x (idx 0)) ≤ p.rank (x (idx 0)) (x (idx 0))
          rw [p.rank_self]; exact hr0.2.2
        · change p.rank (x (idx 1)) (x (idx 0)) + k (x (idx 1)) ≤ p.rank (x (idx 1)) (x (idx 1))
          rw [p.rank_self]; exact hr1.2.1
      · apply Subtype.ext; ext z
        change Equiv.swap (x (idx 0)) (x (idx 1)) z =
          blockingMoveFun (emptyMatching α) (x (idx 0)) (x (idx 1)) z
        unfold blockingMoveFun emptyMatching
        by_cases h0 : z = x (idx 0)
        · subst h0; simp
        · by_cases h1 : z = x (idx 1)
          · subst h1; simp [h0]
          · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, h0, h1]
    | succ t =>
      have hnxt0 : idx (t + 1) = ⟨((idx t).val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [idx]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)])
      have hnxt1 : idx (t + 2) = ⟨((idx (t + 1)).val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [idx]; rw [show t + 2 = (t + 1) + 1 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)])
      have hprev1 : (⟨((idx (t + 1)).val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx t := by
        apply Fin.ext; dsimp [idx]
        have htlt := Nat.mod_lt t (by omega : 0 < m)
        by_cases hlast : t % m + 1 = m
        · have hm1 : (t + 1) % m = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), hlast, Nat.mod_self]
          rw [hm1]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
        · have hm1 : (t + 1) % m = t % m + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
          rw [hm1]
          have : t % m + 1 + m - 1 = t % m + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
      have hprev2 : (⟨((idx (t + 2)).val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx (t + 1) := by
        apply Fin.ext; dsimp [idx]
        have htlt := Nat.mod_lt (t + 1) (by omega : 0 < m)
        by_cases hlast : (t + 1) % m + 1 = m
        · have hm1 : (t + 2) % m = 0 := by
            have : t + 2 = (t + 1) + 1 := by omega
            rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), hlast, Nat.mod_self]
          rw [hm1]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
        · have hm1 : (t + 2) % m = (t + 1) % m + 1 := by
            have : t + 2 = (t + 1) + 1 := by omega
            rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
          rw [hm1]
          have : (t + 1) % m + 1 + m - 1 = (t + 1) % m + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
      have hadj0 := hadj (idx t); rw [← hnxt0] at hadj0
      have hadj1 := hadj (idx (t + 1)); rw [← hnxt1] at hadj1
      have hr1 := hring (idx (t + 1)); rw [hprev1, ← hnxt1] at hr1
      have hr2 := hring (idx (t + 2)); rw [hprev2] at hr2
      have hne01 : x (idx t) ≠ x (idx (t + 1)) := hadj0.ne
      have hne12 : x (idx (t + 1)) ≠ x (idx (t + 2)) := hadj1.ne
      have hne02 : x (idx t) ≠ x (idx (t + 2)) := by
        intro heq
        have hfin := congrArg Fin.val (hx_inj heq)
        dsimp [idx] at hfin
        have htlt := Nat.mod_lt t (by omega : 0 < m)
        have hmod2 : (t + 2) % m = (t % m + 2) % m := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < m)]
        rw [hmod2] at hfin
        by_cases hlt : t % m + 2 < m
        · rw [Nat.mod_eq_of_lt hlt] at hfin; omega
        · have : (t % m + 2) % m = t % m + 2 - m := by
            conv_lhs => rw [show t % m + 2 = (t % m + 2 - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hfin; omega
      refine ⟨singleEdgeMatching_acceptable hadj0, x (idx (t + 1)), x (idx (t + 2)), ?_, ?_⟩
      · have hval1 : (singleEdgeMatching (x (idx t)) (x (idx (t + 1)))).val (x (idx (t + 1))) = x (idx t) :=
          Equiv.swap_apply_right _ _
        have hval2 : (singleEdgeMatching (x (idx t)) (x (idx (t + 1)))).val (x (idx (t + 2))) = x (idx (t + 2)) :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hne02) (Ne.symm hne12)
        refine ⟨hadj1, ?_, ?_, ?_⟩
        · change (singleEdgeMatching _ _).val (x (idx (t + 1))) ≠ x (idx (t + 2))
          rw [hval1]; exact hne02
        · change p.rank _ _ + k _ ≤ p.rank _ ((singleEdgeMatching _ _).val _)
          rw [hval1]; exact hr1.1
        · change p.rank _ _ + k _ ≤ p.rank _ ((singleEdgeMatching _ _).val _)
          rw [hval2, p.rank_self]; exact hr2.2.1
      · apply Subtype.ext; ext z
        change Equiv.swap (x (idx (t + 1))) (x (idx (t + 2))) z =
          blockingMoveFun (singleEdgeMatching (x (idx t)) (x (idx (t + 1)))) (x (idx (t + 1))) (x (idx (t + 2))) z
        have hval1 : (singleEdgeMatching (x (idx t)) (x (idx (t + 1)))).val (x (idx (t + 1))) = x (idx t) :=
          Equiv.swap_apply_right _ _
        have hval2 : (singleEdgeMatching (x (idx t)) (x (idx (t + 1)))).val (x (idx (t + 2))) = x (idx (t + 2)) :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hne02) (Ne.symm hne12)
        unfold blockingMoveFun
        rw [hval1, hval2]
        by_cases hz1 : z = x (idx (t + 1))
        · subst hz1; simp
        · by_cases hz2 : z = x (idx (t + 2))
          · subst hz2; simp [hz1]
          · by_cases hz0 : z = x (idx t)
            · subst hz0; simp [Equiv.swap_apply_of_ne_of_ne hne01 hne02, hne01, hne02]
            · simp [Equiv.swap_apply_of_ne_of_ne hz1 hz2, hz0, hz1, hz2,
                singleEdgeMatching, Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  have hacc0 : Acc (fun μ' μ => VecKBlockingStep G p.rank k μ μ') (seq 0) :=
    hstrong (seq 0) Relation.ReflTransGen.refl
  have hno : ∀ μ, Acc (fun μ' μ => VecKBlockingStep G p.rank k μ μ') μ → ∀ t, seq t = μ → False := by
    intro μ hacc; induction hacc with
    | intro _ _ ih => intro t ht; exact ih (seq (t + 1)) (ht ▸ hsteps t) (t + 1) rfl
  exact hno (seq 0) hacc0 0 rfl

/-! ### 3. Sufficiency & quantitative dynamic-weight potential `dynW` -/

section DynamicWeight

/-- Any acyclic binary relation on a finite type is well-founded (standard pigeonhole). -/
theorem wellFounded_of_no_directed_cycle {β : Type*} [Fintype β] {r : β → β → Prop}
    (hno : ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → β),
      ¬ (∀ i : Fin m, r (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))) :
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
  -- Ensure `a' < b'`, then reverse `chain` from `b'` down to `a' + 1` to get a forward `r`-cycle!
  wlog hlt : a'.val < b'.val generalizing a' b'
  · exact this b' a' (Ne.symm hab') heq.symm (by
      have hne : a'.val ≠ b'.val := fun h => hab' (Fin.ext h); omega)
  let d := b'.val - a'.val
  have hd_pos : 0 < d := by omega
  refine hno d hd_pos (fun i => (chain (b'.val - i.val)).1) fun i => ?_
  have hi := i.isLt
  by_cases hlast : i.val + 1 = d
  · have hmod : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
    have h1 : b'.val - i.val = a'.val + 1 := by omega
    have h2 : b'.val - 0 = b'.val := by omega
    have hstep0 := hchain a'.val
    rw [heq] at hstep0
    simpa [hmod, h1, h2] using hstep0
  · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : b'.val - i.val = (b'.val - (i.val + 1)) + 1 := by omega
    have hstep0 := hchain (b'.val - (i.val + 1))
    simpa [hmod, h1] using hstep0

omit [DecidableEq α] in
/-- Well-foundedness of `activeJumpRel` from `ActiveJumpAcyclic`. -/
theorem wf_activeJumpRel {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ} {k : α → ℕ}
    (hacyc : ActiveJumpAcyclic G rank k) :
    WellFounded (activeJumpRel G rank k) :=
  wellFounded_of_no_directed_cycle hacyc

open Classical in
/-- Auxiliary best jump weight on the `u`-side of edge `e`. -/
noncomputable def bestJumpSide (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ)
    (k : α → ℕ) {e : Sym2 α} (rec : ∀ e', activeJumpRel G rank k e' e → ℕ) (u : α) : ℕ :=
  (Finset.univ : Finset α).sup fun z =>
    if h : activeJumpRel G rank k s(u, z) e then rec s(u, z) h else 0

open Classical in
/-- Dynamic edge weight `dynW e` defined by well-founded recursion on `activeJumpRel`. -/
noncomputable def dynW (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ) (k : α → ℕ)
    (hacyc : ActiveJumpAcyclic G rank k) : Sym2 α → ℕ :=
  (wf_activeJumpRel hacyc).fix fun e rec =>
    if h : ∃ u v, e = s(u, v) ∧ G.Adj u v then
      let u := Classical.choose h
      let v := Classical.choose (Classical.choose_spec h)
      1 + bestJumpSide G rank k rec u + bestJumpSide G rank k rec v
    else 0

open Classical in
/-- Unfolding equation for `dynW` at any adjacent pair `s(u, v)`. -/
theorem dynW_eq {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ} {k : α → ℕ}
    (hacyc : ActiveJumpAcyclic G rank k) {u v : α} (huv : G.Adj u v) :
    dynW G rank k hacyc s(u, v) =
      1 +
      ((Finset.univ : Finset α).sup fun z =>
        if activeJumpRel G rank k s(u, z) s(u, v) then dynW G rank k hacyc s(u, z) else 0) +
      ((Finset.univ : Finset α).sup fun z =>
        if activeJumpRel G rank k s(v, z) s(u, v) then dynW G rank k hacyc s(v, z) else 0) := by
  have hfix := WellFounded.fix_eq (wf_activeJumpRel hacyc)
    (fun e rec =>
      if h : ∃ u' v', e = s(u', v') ∧ G.Adj u' v' then
        let u' := Classical.choose h
        let v' := Classical.choose (Classical.choose_spec h)
        1 + bestJumpSide G rank k rec u' + bestJumpSide G rank k rec v'
      else 0) s(u, v)
  have hex : ∃ u' v', s(u, v) = s(u', v') ∧ G.Adj u' v' := ⟨u, v, rfl, huv⟩
  change dynW G rank k hacyc s(u, v) = _ at hfix
  rw [dif_pos hex] at hfix
  let u' := Classical.choose hex
  let v' := Classical.choose (Classical.choose_spec hex)
  have huv' : s(u, v) = s(u', v') ∧ G.Adj u' v' :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hfix' : dynW G rank k hacyc s(u, v) =
      1 + bestJumpSide G rank k (fun e' _ => dynW G rank k hacyc e') u' +
        bestJumpSide G rank k (fun e' _ => dynW G rank k hacyc e') v' := hfix
  have hside : ∀ a : α, bestJumpSide G rank k (e := s(u, v)) (fun e' _ => dynW G rank k hacyc e') a =
      ((Finset.univ : Finset α).sup fun z =>
        if activeJumpRel G rank k s(a, z) s(u, v) then dynW G rank k hacyc s(a, z) else 0) := by
    intro a; unfold bestJumpSide; congr 1
  rw [hside u', hside v'] at hfix'
  have heq : s(u, v) = s(u', v') := huv'.1
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv] at hfix'; exact hfix'
  · rw [← hu, ← hv] at hfix'; omega

theorem dynW_pos {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ} {k : α → ℕ}
    (hacyc : ActiveJumpAcyclic G rank k) {u v : α} (huv : G.Adj u v) :
    1 ≤ dynW G rank k hacyc s(u, v) := by
  rw [dynW_eq hacyc huv]; omega

theorem dynW_ge_step {G : SimpleGraph α} [DecidableRel G.Adj] {rank : α → α → ℕ} {k : α → ℕ}
    (hacyc : ActiveJumpAcyclic G rank k) {u v : α} (huv : G.Adj u v)
    (mu mv : ℕ)
    (hmu : mu = 0 ∨ ∃ u', activeJumpRel G rank k s(u, u') s(u, v) ∧ mu = dynW G rank k hacyc s(u, u'))
    (hmv : mv = 0 ∨ ∃ v', activeJumpRel G rank k s(v, v') s(u, v) ∧ mv = dynW G rank k hacyc s(v, v')) :
    1 + mu + mv ≤ dynW G rank k hacyc s(u, v) := by
  classical
  rw [dynW_eq hacyc huv]
  have h1 : mu ≤ (Finset.univ : Finset α).sup fun z =>
      if activeJumpRel G rank k s(u, z) s(u, v) then dynW G rank k hacyc s(u, z) else 0 := by
    rcases hmu with rfl | ⟨u', hrel, rfl⟩
    · exact Nat.zero_le _
    · calc dynW G rank k hacyc s(u, u')
          = (if activeJumpRel G rank k s(u, u') s(u, v) then dynW G rank k hacyc s(u, u') else 0) := by
            rw [if_pos hrel]
        _ ≤ _ := Finset.le_sup (f := fun z => if activeJumpRel G rank k s(u, z) s(u, v) then
            dynW G rank k hacyc s(u, z) else 0) (Finset.mem_univ u')
  have h2 : mv ≤ (Finset.univ : Finset α).sup fun z =>
      if activeJumpRel G rank k s(v, z) s(u, v) then dynW G rank k hacyc s(v, z) else 0 := by
    rcases hmv with rfl | ⟨v', hrel, rfl⟩
    · exact Nat.zero_le _
    · calc dynW G rank k hacyc s(v, v')
          = (if activeJumpRel G rank k s(v, v') s(u, v) then dynW G rank k hacyc s(v, v') else 0) := by
            rw [if_pos hrel]
        _ ≤ _ := Finset.le_sup (f := fun z => if activeJumpRel G rank k s(v, z) s(u, v) then
            dynW G rank k hacyc s(v, z) else 0) (Finset.mem_univ v')
  omega

/-- Any set of distinct matched non-self edges of a matching `μ` has cardinality at most `|α| / 2`. -/
private theorem card_matched_edgeSet_le (μ : Matching α) (D : Finset (Sym2 α))
    (hD : ∀ e ∈ D, ∃ x y : α, e = s(x, y) ∧ x ≠ y ∧ μ.val x = y) :
    D.card ≤ Fintype.card α / 2 := by
  classical
  -- Map each vertex `x` matched by an edge `s(x, μ x) ∈ D` to `s(x, μ x)`: each `e ∈ D` has 2 preimages!
  let f : α → Sym2 α := fun x => s(x, μ.val x)
  have hfiber : ∀ e ∈ D, 2 ≤ (Finset.univ.filter (fun x => f x = e)).card := by
    intro e he
    obtain ⟨x, y, rfl, hxy, hμx⟩ := hD e he
    have hμy : μ.val y = x := by rw [← hμx, μ.2]
    have hx : x ∈ Finset.univ.filter (fun z => f z = s(x, y)) := by
      simp [f, hμx]
    have hy : y ∈ Finset.univ.filter (fun z => f z = s(x, y)) := by
      simp [f, hμy]
    have hsub : ({x, y} : Finset α) ⊆ Finset.univ.filter (fun z => f z = s(x, y)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    exact hcard ▸ Finset.card_le_card hsub
  have hsum : 2 * D.card ≤ ∑ e ∈ D, (Finset.univ.filter (fun x => f x = e)).card := by
    calc 2 * D.card = ∑ _e ∈ D, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ D, (Finset.univ.filter (fun x => f x = e)).card := Finset.sum_le_sum hfiber
  have hle : ∑ e ∈ D, (Finset.univ.filter (fun x => f x = e)).card ≤ Fintype.card α := by
    rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2
      exact hne (hz1.2.symm.trans hz2.2))]
    exact Finset.card_le_univ _
  omega

/-- **Quantitative dynamic-weight convergence bound**: whenever `ActiveJumpAcyclic G p.rank k` holds
and every active edge satisfies `dynW ≤ W`, every vector-`k`-dynamics from **any** acceptable
initial matching has length at most `(Fintype.card α / 2) * W`. -/
theorem vecStrongConvergesIn_of_activeJumpAcyclic_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ}
    (hacyc : ActiveJumpAcyclic G p.rank k) (W : ℕ)
    (hW : ∀ e : Sym2 α, IsActiveEdge G p.rank k e → dynW G p.rank k hacyc e ≤ W) :
    VecStrongConvergesIn G p.rank k ((Fintype.card α / 2) * W) := by
  classical
  intro h σ ⟨hacc0, hsteps⟩
  let w : Sym2 α → ℕ := dynW G p.rank k hacyc
  -- Inductively construct for every `t ≤ h` a Finset `D` of active matched edges of `σ t` with `t ≤ ∑ e ∈ D, w e`.
  have hbuild : ∀ (t : ℕ) (ht : t ≤ h),
      ∃ D : Finset (Sym2 α),
        (∀ e ∈ D, IsActiveEdge G p.rank k e) ∧
        (∀ e ∈ D, ∃ x y : α, e = s(x, y) ∧ x ≠ y ∧ (σ ⟨t, by omega⟩).val x = y) ∧
        t ≤ ∑ e ∈ D, w e := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨D, hDact, hDmat, hDsum⟩ := ih (by omega)
      have hstep := hsteps ⟨t, by omega⟩
      rcases hstep with ⟨hacct, u, v, hb, hnext⟩
      set μ := σ ⟨t, by omega⟩
      set μ' := σ ⟨t + 1, by omega⟩
      have hμ'_eq : μ' = blockingMove μ (G.ne_of_adj hb.1) hb.2.1 := hnext
      have huv_act : IsActiveEdge G p.rank k s(u, v) := isActiveEdge_of_vecKBlockingPair p hacct hb
      let eu : Sym2 α := s(u, μ.val u)
      let ev : Sym2 α := s(v, μ.val v)
      -- Edges in `D` strictly preserved in `μ'` are those distinct from `eu` and `ev`
      let Drem : Finset (Sym2 α) := (D.erase eu).erase ev
      let D' : Finset (Sym2 α) := insert s(u, v) Drem
      have hne_uv : s(u, v) ∉ D := by
        intro hmem
        obtain ⟨x, y, heq, _, hμx⟩ := hDmat s(u, v) hmem
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb.2.1 hμx
        · exact hb.2.1 (by rw [← hμx]; exact μ.2 v)
      have hne_uv_rem : s(u, v) ∉ Drem := fun hm =>
        hne_uv (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      -- Bound weights of `eu` (if in `D`) and `ev` (if in `D \ {eu}`)
      let wu : ℕ := if eu ∈ D then w eu else 0
      let wv : ℕ := if ev ∈ D.erase eu then w ev else 0
      have hmu : wu = 0 ∨ ∃ u', activeJumpRel G p.rank k s(u, u') s(u, v) ∧ wu = w s(u, u') := by
        by_cases hmem : eu ∈ D
        · right
          refine ⟨μ.val u, ⟨hDact eu hmem, huv_act, u, μ.val u, v, rfl, rfl, hb.2.2.1⟩, ?_⟩
          simp [wu, hmem, eu]
        · left; simp [wu, hmem]
      have hmv : wv = 0 ∨ ∃ v', activeJumpRel G p.rank k s(v, v') s(u, v) ∧ wv = w s(v, v') := by
        by_cases hmem : ev ∈ D.erase eu
        · right
          have hmemD : ev ∈ D := Finset.mem_of_mem_erase hmem
          refine ⟨μ.val v, ⟨hDact ev hmemD, huv_act, v, μ.val v, u, rfl, Sym2.eq_swap, hb.2.2.2⟩, ?_⟩
          simp [wv, hmem, ev]
        · left; simp [wv, hmem]
      have hstepW : 1 + wu + wv ≤ w s(u, v) := dynW_ge_step hacyc hb.1 wu wv hmu hmv
      -- Relate `∑ e ∈ D, w e` to `∑ e ∈ Drem, w e + wu + wv`
      have hsum_er1 : ∑ e ∈ D, w e = ∑ e ∈ D.erase eu, w e + wu := by
        by_cases hmem : eu ∈ D
        · simp only [wu, if_pos hmem]; rw [add_comm, Finset.add_sum_erase D w hmem]
        · simp only [wu, if_neg hmem, add_zero, Finset.erase_eq_of_notMem hmem]
      have hsum_er2 : ∑ e ∈ D.erase eu, w e = ∑ e ∈ Drem, w e + wv := by
        by_cases hmem : ev ∈ D.erase eu
        · simp only [wv, if_pos hmem, Drem]; rw [add_comm, Finset.add_sum_erase (D.erase eu) w hmem]
        · simp only [wv, if_neg hmem, add_zero, Drem, Finset.erase_eq_of_notMem hmem]
      have hsumD' : ∑ e ∈ D', w e = w s(u, v) + ∑ e ∈ Drem, w e :=
        Finset.sum_insert hne_uv_rem
      refine ⟨D', ?_, ?_, by omega⟩
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact huv_act
        · exact hDact e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | he
        · refine ⟨u, v, rfl, hb.1.ne, ?_⟩
          rw [hμ'_eq]; exact blockingMove_apply_left μ (G.ne_of_adj hb.1) hb.2.1
        · have he1 : e ≠ ev := (Finset.mem_erase.mp he).1
          have he2 : e ∈ D.erase eu := (Finset.mem_erase.mp he).2
          have he3 : e ≠ eu := (Finset.mem_erase.mp he2).1
          have heD : e ∈ D := (Finset.mem_erase.mp he2).2
          obtain ⟨x, y, rfl, hxy, hμx⟩ := hDmat e heD
          have hμy : μ.val y = x := by rw [← hμx, μ.2]
          have hxu : x ≠ u := fun h => he3 (by subst h; dsimp [eu]; rw [hμx])
          have hxv : x ≠ v := fun h => he1 (by subst h; dsimp [ev]; rw [hμx])
          have hxmu : x ≠ μ.val u := fun h => he3 (by
            have hux : u = y := by rw [← hμx, h, μ.2]
            rw [h, ← hux, Sym2.eq_swap])
          have hxmv : x ≠ μ.val v := fun h => he1 (by
            have hvx : v = y := by rw [← hμx, h, μ.2]
            rw [h, ← hvx, Sym2.eq_swap])
          refine ⟨x, y, rfl, hxy, ?_⟩
          rw [hμ'_eq]
          change blockingMoveFun μ u v x = y
          unfold blockingMoveFun
          rw [if_neg hxu, if_neg hxv, if_neg (by rintro (h | h); exact hxmu h; exact hxmv h)]
          exact hμx
  obtain ⟨Dh, hDact, hDmat, hDsum⟩ := hbuild h le_rfl
  have hsum_le : ∑ e ∈ Dh, w e ≤ Dh.card * W := by
    calc ∑ e ∈ Dh, w e ≤ ∑ _e ∈ Dh, W := Finset.sum_le_sum (fun e he => hW e (hDact e he))
      _ = Dh.card * W := by simp
  have hcard_le : Dh.card ≤ Fintype.card α / 2 := card_matched_edgeSet_le (σ ⟨h, by omega⟩) Dh hDmat
  exact le_trans hDsum (le_trans hsum_le (Nat.mul_le_mul_right W hcard_le))

/-- **Sufficiency**: if `ActiveJumpAcyclic G p.rank k`, then `VecStrongConverges G p.rank k` holds. -/
theorem vecStrongConverges_of_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hacyc : ActiveJumpAcyclic G p.rank k) :
    VecStrongConverges G p.rank k := by
  classical
  let W := (Finset.univ : Finset (Sym2 α)).sup (dynW G p.rank k hacyc)
  have hbound := vecStrongConvergesIn_of_activeJumpAcyclic_bound p hacyc W (fun e _ =>
    Finset.le_sup (f := dynW G p.rank k hacyc) (Finset.mem_univ e))
  exact hbound.toStrongConverges

/-! ### 4. Main Exact Single-Instance Equivalence Theorems & Computable Decision Procedure -/

/-- **Theorem 5a (Single-instance characterization of `VecStrongConverges`)**:
For every finite graph `G`, every strict preference profile `p`, and every per-agent threshold
`k : α → ℕ` (`∀ v, 1 ≤ k v`), `VecStrongConverges G p.rank k` holds if and only if the directed
active-jump graph `activeJumpRel G p.rank k` is acyclic. -/
theorem vecStrongConverges_iff_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    VecStrongConverges G p.rank k ↔ ActiveJumpAcyclic G p.rank k := by
  constructor
  · intro hstrong
    by_contra hcyc
    exact not_vecStrongConvergesFromEmpty_of_not_activeJumpAcyclic p hk hcyc hstrong.toFromEmpty
  · exact vecStrongConverges_of_activeJumpAcyclic p

/-- **Theorem 5b (Single-instance characterization of `VecStrongConvergesFromEmpty`)**:
For every single instance `(G, p, k)`, `VecStrongConvergesFromEmpty G p.rank k` holds if and only if
the directed active-jump graph `activeJumpRel G p.rank k` is acyclic. -/
theorem vecStrongConvergesFromEmpty_iff_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    VecStrongConvergesFromEmpty G p.rank k ↔ ActiveJumpAcyclic G p.rank k := by
  constructor
  · intro hstrong
    by_contra hcyc
    exact not_vecStrongConvergesFromEmpty_of_not_activeJumpAcyclic p hk hcyc hstrong
  · intro hacyc
    exact (vecStrongConverges_of_activeJumpAcyclic p hacyc).toFromEmpty

/-- **Theorem 5c (Instance-by-instance equivalence of arbitrary-start and empty-start strong
convergence)**: For every single `(G, p, k)`, `VecStrongConverges` and `VecStrongConvergesFromEmpty`
are equivalent. -/
theorem vecStrongConverges_iff_vecStrongConvergesFromEmpty {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    VecStrongConverges G p.rank k ↔ VecStrongConvergesFromEmpty G p.rank k := by
  rw [vecStrongConverges_iff_activeJumpAcyclic p hk,
    vecStrongConvergesFromEmpty_iff_activeJumpAcyclic p hk]

/-- Scalar specialization of Theorem 5a (`StrongConverges ↔ ActiveJumpAcyclic`). -/
theorem strongConverges_iff_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) :
    StrongConverges G p.rank k ↔ ActiveJumpAcyclic G p.rank (fun _ => k) := by
  rw [strongConverges_iff_vec, vecStrongConverges_iff_activeJumpAcyclic p (fun _ => hk)]

/-- Scalar specialization of Theorem 5c (`StrongConverges ↔ StrongConvergesFromEmpty` per instance). -/
theorem strongConverges_iff_strongConvergesFromEmpty {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) :
    StrongConverges G p.rank k ↔ StrongConvergesFromEmpty G p.rank k := by
  rw [strongConverges_iff_vec, strongConvergesFromEmpty_iff_vec]
  exact vecStrongConverges_iff_vecStrongConvergesFromEmpty p (fun _ => hk)

/-- Computable reachability step on a finite graph: `reachUpTo adj n a b = true` iff there is a
directed walk of length `1 ≤ l ≤ n` from `a` to `b`. -/
def reachUpTo {β : Type*} [Fintype β] (adj : β → β → Bool) : ℕ → β → β → Bool
  | 0, _, _ => false
  | n + 1, a, b => adj a b || decide (∃ c : β, adj a c = true ∧ reachUpTo adj n c b = true)

private theorem reachUpTo_spec {β : Type*} [Fintype β] (adj : β → β → Bool) :
    ∀ (n : ℕ) (a b : β), reachUpTo adj n a b = true ↔
      ∃ (l : ℕ), 1 ≤ l ∧ l ≤ n ∧ ∃ p : Fin (l + 1) → β,
        p 0 = a ∧ p ⟨l, Nat.lt_succ_self l⟩ = b ∧
        ∀ i : Fin l, adj (p i.castSucc) (p i.succ) = true := by
  intro n
  induction n with
  | zero =>
    intro a b; simp only [reachUpTo, Bool.false_eq_true, false_iff]
    rintro ⟨l, h1, h0, _⟩; omega
  | succ n ih =>
    intro a b
    simp only [reachUpTo, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hab | ⟨c, hac, hcb⟩)
      · refine ⟨1, le_rfl, by omega, fun i => if i.val = 0 then a else b, rfl, rfl, ?_⟩
        intro i; have : i.val = 0 := by omega
        simpa [Fin.castSucc, Fin.succ, this] using hab
      · obtain ⟨l, hl1, hln, p, hp0, hpl, hsteps⟩ := (ih c b).mp hcb
        refine ⟨l + 1, by omega, by omega,
          fun i => if h0 : i.val = 0 then a else p ⟨i.val - 1, by omega⟩,
          by simp, by simp [hpl], ?_⟩
        intro i
        by_cases h0 : i.val = 0
        · simp [Fin.castSucc, Fin.succ, h0, hp0, hac]
        · have h1 : (i.castSucc : Fin (l + 2)).val ≠ 0 := by simp [Fin.castSucc, h0]
          have h2 : (i.succ : Fin (l + 2)).val ≠ 0 := by simp [Fin.succ]
          have hst := hsteps ⟨i.val - 1, by omega⟩
          change adj (if h : (i.castSucc : Fin (l + 2)).val = 0 then a else p ⟨(i.castSucc : Fin (l + 2)).val - 1, _⟩)
            (if h : (i.succ : Fin (l + 2)).val = 0 then a else p ⟨(i.succ : Fin (l + 2)).val - 1, _⟩) = true
          rw [dif_neg h1, dif_neg h2]
          simpa [Fin.castSucc, Fin.succ, show i.val - 1 + 1 = i.val by omega] using hst
    · rintro ⟨l, hl1, hln, p, hp0, hpl, hsteps⟩
      by_cases hl : l = 1
      · left; subst hl
        have h0 := hsteps ⟨0, by omega⟩
        have h1 : (⟨0, by omega⟩ : Fin 1).castSucc = 0 := rfl
        have h2 : (⟨0, by omega⟩ : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
        rw [h1, h2, hp0, hpl] at h0
        exact h0
      · right
        refine ⟨p ⟨1, by omega⟩, ?_, (ih _ _).mpr ⟨l - 1, by omega, by omega,
          fun i => p ⟨i.val + 1, by omega⟩, rfl, by simpa [show l - 1 + 1 = l by omega] using hpl, ?_⟩⟩
        · have h0 := hsteps ⟨0, by omega⟩
          have h1 : (⟨0, by omega⟩ : Fin l).castSucc = 0 := rfl
          have h2 : (⟨0, by omega⟩ : Fin l).succ = ⟨1, by omega⟩ := rfl
          rw [h1, h2, hp0] at h0
          exact h0
        · intro i
          have hst := hsteps ⟨i.val + 1, by omega⟩
          simpa [Fin.castSucc, Fin.succ] using hst

/-- Computable Boolean adjacency predicate for `activeJumpRel`. -/
def activeJumpBool (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ) (k : α → ℕ)
    (e₁ e₂ : Sym2 α) : Bool :=
  let act := fun e : Sym2 α =>
    decide (∃ u v : α, e = s(u, v) ∧ G.Adj u v ∧
      rank u v + k u ≤ G.degree u + 1 ∧ rank v u + k v ≤ G.degree v + 1)
  act e₁ && act e₂ &&
    decide (∃ x y₁ y₂ : α, e₁ = s(x, y₁) ∧ e₂ = s(x, y₂) ∧ rank x y₂ + k x ≤ rank x y₁)

private theorem activeJumpBool_eq_true (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (e₁ e₂ : Sym2 α) :
    activeJumpBool G rank k e₁ e₂ = true ↔ activeJumpRel G rank k e₁ e₂ := by
  simp [activeJumpBool, activeJumpRel, IsActiveEdge, and_assoc]

/-- Computable Boolean decision specification for single-instance strong convergence:
returns `true` iff the directed active-jump graph `activeJumpRel G rank k` has no directed cycle.
(The criterion `ActiveJumpAcyclic` can be decided in `O(|E| · Δ)` steps by a standard cycle test
on a digraph with at most `|E|` vertices, not formalized; `checkStrongConverges` is a computable
Boolean function with a Lean proof that it is correct; it is a specification, not an efficient
algorithm.) -/
def checkStrongConverges (G : SimpleGraph α) [DecidableRel G.Adj] (rank : α → α → ℕ)
    (k : α → ℕ) : Bool :=
  let adj := activeJumpBool G rank k
  let N := Fintype.card (Sym2 α)
  decide (∀ e : Sym2 α, reachUpTo adj N e e = false)

/-- **Theorem 5d (Correctness of the computable Boolean decision function)**:
`checkStrongConverges G p.rank k = true ↔ VecStrongConverges G p.rank k` (and equivalently
`VecStrongConvergesFromEmpty G p.rank k`). -/
theorem checkStrongConverges_iff_vecStrongConverges {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    checkStrongConverges G p.rank k = true ↔ VecStrongConverges G p.rank k := by
  rw [vecStrongConverges_iff_activeJumpAcyclic p hk]
  simp only [checkStrongConverges, decide_eq_true_eq, Bool.eq_false_iff, ne_eq]
  constructor
  · intro hno m hm c hc
    have hex : ∃ m' : ℕ, ∃ hm' : 0 < m', ∃ c' : Fin m' → Sym2 α,
        ∀ i : Fin m', activeJumpRel G p.rank k (c' i) (c' ⟨(i.val + 1) % m', Nat.mod_lt _ hm'⟩) :=
      ⟨m, hm, c, hc⟩
    classical
    let m0 := Nat.find hex
    obtain ⟨hm0, c0, hc0⟩ := Nat.find_spec hex
    have hm0_le : m0 ≤ Fintype.card (Sym2 α) := by
      by_contra hgt
      have hlt : Fintype.card (Sym2 α) < Fintype.card (Fin m0) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt c0 hlt
      wlog hlt_ab : a.val < b.val generalizing a b
      · exact this b a (Ne.symm hab) heq.symm (by
          have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega)
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m0 := by have := b.isLt; omega
      refine Nat.find_min hex hd_lt ⟨hd_pos, fun i => c0 ⟨a.val + i.val, by omega⟩, ?_⟩
      intro i
      have hi := i.isLt
      have hst : activeJumpRel G p.rank k (c0 ⟨a.val + i.val, by omega⟩)
          (c0 ⟨(a.val + i.val + 1) % m0, Nat.mod_lt _ hm0⟩) := hc0 ⟨a.val + i.val, by omega⟩
      by_cases hlast : i.val + 1 = d
      · have hmod : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have h1 : (a.val + i.val + 1) % m0 = b.val := by
          have : a.val + i.val + 1 = b.val := by omega
          rw [this, Nat.mod_eq_of_lt b.isLt]
        have heq_b : c0 ⟨(a.val + i.val + 1) % m0, Nat.mod_lt _ hm0⟩ = c0 ⟨a.val + 0, by omega⟩ := by
          have hfin : (⟨(a.val + i.val + 1) % m0, Nat.mod_lt _ hm0⟩ : Fin m0) = b := Fin.ext h1
          rw [hfin, ← heq]; rfl
        simpa [hmod, heq_b] using hst
      · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : (a.val + i.val + 1) % m0 = a.val + (i.val + 1) :=
          Nat.mod_eq_of_lt (by have := b.isLt; omega)
        simpa [hmod, h1] using hst
    refine hno (c0 ⟨0, hm0⟩) ((reachUpTo_spec _ _ _ _).mpr ⟨m0, by omega, hm0_le,
      fun i => c0 ⟨i.val % m0, Nat.mod_lt _ hm0⟩, rfl, by simp [Nat.mod_self], ?_⟩)
    intro i
    rw [activeJumpBool_eq_true]
    have hi := i.isLt
    have h1 : i.val % m0 = i.val := Nat.mod_eq_of_lt hi
    have hst : activeJumpRel G p.rank k (c0 ⟨i.val, hi⟩)
        (c0 ⟨(i.val + 1) % m0, Nat.mod_lt _ hm0⟩) := hc0 ⟨i.val, hi⟩
    simpa [Fin.castSucc, Fin.succ, h1] using hst
  · intro hacyc e hreach
    obtain ⟨l, hl1, _, q, hq0, hql, hsteps⟩ := (reachUpTo_spec _ _ _ _).mp hreach
    refine hacyc l (by omega) (fun i => q i.castSucc) fun i => ?_
    have hst := (activeJumpBool_eq_true G p.rank k _ _).mp (hsteps i)
    have hi := i.isLt
    by_cases hlast : i.val + 1 = l
    · have hmod : (i.val + 1) % l = 0 := by rw [hlast, Nat.mod_self]
      have hsucc : q i.succ = q 0 := by
        have : i.succ = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by simp [Fin.succ, hlast])
        rw [this, hql, ← hq0]
      simpa [hmod, hsucc] using hst
    · have hmod : (i.val + 1) % l = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Fin.castSucc, Fin.succ, hmod] using hst

end DynamicWeight

end Roommates.Convergence.SingleInstance
