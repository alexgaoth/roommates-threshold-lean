import RoommatesGraph.MaxDegBound
import RoommatesGraph.CompleteLower
import RoommatesGraph.Mono
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Independence number at most 2: elementary Sumner dichotomy and `K(G) ≤ k` bounds (Theorem 32)

We give a self-contained augmenting-path proof (without Tutte's theorem) that every even-order
induced subgraph `G[S]` with independence number `α(G[S]) ≤ 2` either admits a perfect matching or
decomposes into two disjoint odd cliques `K_{2a+1} ⊔ K_{2b+1}` (`even_alpha_le_two_dichotomy`),
yielding Sumner's theorem for `α ≤ 2` (`exists_pm_of_connected_even_alpha_le_two`).

From this dichotomy we derive three pure end-statement threshold theorems depending only on
`(G, k)` and graph structure (with **no minimum-degree hypothesis**):

* `Roommates.graphBound_of_even_alpha_le_two_no_maxDeg_claw` /
  `Roommates.graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw`:
  for any `k ≥ 1` and even-order `G` with `Δ(G) ≤ 2 * k` and `α(G) ≤ 2`, if `G` contains no
  `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices all have degree `2 * k`, then
  `K(G) ≤ k`.
* `Roommates.graphThreshold_le_of_even_coBipartite_no_maxDeg_claw`:
  specialization to even-order co-bipartite graphs (vertex set covered by two cliques).
* `Roommates.graphThreshold_le_of_disconnected_alpha_le_two`:
  for every `k ≥ 3`, every **disconnected** graph (even or odd order) with `α(G) ≤ 2` and
  `Δ(G) ≤ 2 * k` satisfies `K(G) ≤ k` (sharp at `k = 1` via `K_3 ⊔ K_3` and `k = 2` via
  `K_5 ⊔ K_5`).
-/

namespace Roommates

section EvenAlphaTwo

variable {α : Type*} [Fintype α]

/-- Helper: the number of moved vertices of any matching is even. -/
private lemma two_dvd_card_moved_a2 [DecidableEq α] (μ : Matching α) :
    2 ∣ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
  have haux : ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x) → 2 ∣ S.card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hS hinv
      by_cases hemp : S = ∅
      · rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have ⟨hmxS, hmx⟩ := hinv x hx
        let S' := (S.erase x).erase (μ.val x)
        have hmx_in : μ.val x ∈ S.erase x := Finset.mem_erase.mpr ⟨hmx, hmxS⟩
        have hS'_card : S'.card + 2 = S.card := by
          rw [Finset.card_erase_of_mem hmx_in, Finset.card_erase_of_mem hx]
          have := Finset.card_pos.mpr ⟨μ.val x, hmx_in⟩
          have := Finset.card_erase_of_mem hx
          omega
        have hinv' : ∀ z ∈ S', μ.val z ∈ S' ∧ μ.val z ≠ z := by
          intro z hz
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          have ⟨hmzS, hmz⟩ := hinv z hz2.2
          refine ⟨Finset.mem_erase.mpr ⟨fun h ↦ hz2.1 (by rw [← μ.2 z, h, μ.2 x]),
            Finset.mem_erase.mpr ⟨fun h ↦ hz1.1 (by rw [← μ.2 z, h]), hmzS⟩⟩, hmz⟩
        obtain ⟨r, hr⟩ := ih S'.card (by omega) S' rfl hinv'
        exact ⟨r + 1, by omega⟩
  exact haux _ _ rfl (fun x hx ↦ by
    have hmx := (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hmx (h.symm.trans (μ.2 x))⟩, hmx⟩)

omit [Fintype α] in
/-- Helper: even-size cliques have a perfect matching. -/
private lemma exists_clique_pm_a2 [DecidableEq α] {G : SimpleGraph α} :
    ∀ (m : ℕ) (S : Finset α),
      S.card = 2 * m → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  intro m
  induction m with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun x ↦ by simp [emptyMatching]⟩
  | succ r ih =>
    intro S hS hclq
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hS]; omega :
      0 < (S.erase a).card)
    have ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
    have hab : G.Adj a b := hclq a ha b hb hba.symm
    let S' := (S.erase a).erase b
    have hS'_card : S'.card = 2 * r := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hS]; omega
    obtain ⟨ν', hacc', hsupp'⟩ := ih S' hS'_card
      (fun x hx y hy hxy ↦ hclq x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy)
    have hfa : ν'.val a = a := by
      by_contra hm
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((hsupp' a).mp hm)).2).1 rfl
    have hfb : ν'.val b = b := by
      by_contra hm
      exact (Finset.mem_erase.mp ((hsupp' b).mp hm)).1 rfl
    let e : Matching α := ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩
    have he_acc : IsAcceptable G e := by
      intro x
      by_cases h1 : x = a; · right; rw [h1]; show G.Adj a (Equiv.swap a b a); rw [Equiv.swap_apply_left]; exact hab
      by_cases h2 : x = b; · right; rw [h2]; show G.Adj b (Equiv.swap a b b); rw [Equiv.swap_apply_right]; exact hab.symm
      · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hdisj : ∀ x, e.val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = a; · exact h1 ▸ hfa
      by_cases h2 : x = b; · exact h2 ▸ hfb
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    refine ⟨unionDisjoint ν' e hdisj, isAcceptable_unionDisjoint hdisj hacc' he_acc, ?_⟩
    intro x
    constructor
    · intro hx
      by_cases h1 : x = a; · exact h1 ▸ ha
      by_cases h2 : x = b; · exact h2 ▸ hb
      by_cases hm : ν'.val x ≠ x
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hsupp' x).mp hm))
      · push_neg at hm; rw [unionDisjoint_apply_of_fixed hdisj hm] at hx
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    · intro hx
      by_cases h1 : x = a
      · rw [h1, unionDisjoint_apply_of_fixed hdisj hfa]; show Equiv.swap a b a ≠ a
        rw [Equiv.swap_apply_left]; exact hba
      by_cases h2 : x = b
      · rw [h2, unionDisjoint_apply_of_fixed hdisj hfb]; show Equiv.swap a b b ≠ b
        rw [Equiv.swap_apply_right]; exact hba.symm
      · have hm : ν'.val x ≠ x := (hsupp' x).mpr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩)
        rw [unionDisjoint_apply_of_moved hdisj hm]; exact hm

omit [Fintype α] in
/-- Helper: build an augmented matching from a length-3 augmenting path `u - x - y - v`
where `u, v` are fixed by `ν`, `ν x = y`, and `u ~ x`, `v ~ y`. -/
private lemma augment_len3_a2 [DecidableEq α] {G : SimpleGraph α} {S : Finset α}
    (ν : Matching α) (hacc : IsAcceptable G ν) (hsupp : ∀ z, ν.val z ≠ z → z ∈ S)
    {u v x y : α} (huS : u ∈ S) (hvS : v ∈ S)
    (hfu : ν.val u = u) (hfv : ν.val v = v) (huv : u ≠ v)
    (hxy_eq : ν.val x = y) (hxy_ne : x ≠ y)
    (hux : G.Adj u x) (hvy : G.Adj v y) :
    ∃ ν' : Matching α, IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z → z ∈ S) ∧
      (S.filter fun z ↦ ν'.val z ≠ z).card = (S.filter fun z ↦ ν.val z ≠ z).card + 2 := by
  have hyx_eq : ν.val y = x := by rw [← hxy_eq, ν.2 x]
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := fun h ↦ hxy_ne (by rw [← hyx_eq, ← h, hfu])
  have hvx_ne : v ≠ x := fun h ↦ hxy_ne (by rw [← hxy_eq, ← h, hfv])
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  let f : α → α := fun z ↦
    if z = u then x
    else if z = x then u
    else if z = y then v
    else if z = v then y
    else ν.val z
  have hfu' : f u = x := by simp [f]
  have hfx' : f x = u := by simp [f, hux_ne.symm]
  have hfy' : f y = v := by simp [f, huy_ne.symm, hxy_ne.symm]
  have hfv' : f v = y := by simp [f, huv.symm, hvx_ne, hvy_ne]
  have hf_other : ∀ z, z ≠ u → z ≠ x → z ≠ y → z ≠ v → f z = ν.val z := fun z h1 h2 h3 h4 ↦ by
    simp [f, h1, h2, h3, h4]
  have hf_inv : Function.Involutive f := by
    intro z
    by_cases h1 : z = u; · rw [h1, hfu', hfx']
    by_cases h2 : z = x; · rw [h2, hfx', hfu']
    by_cases h3 : z = y; · rw [h3, hfy', hfv']
    by_cases h4 : z = v; · rw [h4, hfv', hfy']
    · have hnz1 : ν.val z ≠ u := fun h ↦ h1 (by rw [← ν.2 z, h, hfu])
      have hnz2 : ν.val z ≠ x := fun h ↦ h3 (by rw [← ν.2 z, h, hxy_eq])
      have hnz3 : ν.val z ≠ y := fun h ↦ h2 (by rw [← ν.2 z, h, hyx_eq])
      have hnz4 : ν.val z ≠ v := fun h ↦ h4 (by rw [← ν.2 z, h, hfv])
      rw [hf_other z h1 h2 h3 h4, hf_other (ν.val z) hnz1 hnz2 hnz3 hnz4, ν.2 z]
  let ν' : Matching α := ⟨hf_inv.toPerm f, hf_inv⟩
  have hacc' : IsAcceptable G ν' := by
    intro z; show f z = z ∨ G.Adj z (f z)
    by_cases h1 : z = u; · right; rw [h1, hfu']; exact hux
    by_cases h2 : z = x; · right; rw [h2, hfx']; exact hux.symm
    by_cases h3 : z = y; · right; rw [h3, hfy']; exact hvy.symm
    by_cases h4 : z = v; · right; rw [h4, hfv']; exact hvy
    · rw [hf_other z h1 h2 h3 h4]; exact hacc z
  have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
    intro z hz; change f z ≠ z at hz
    by_cases h1 : z = u; · exact h1 ▸ huS
    by_cases h2 : z = x; · exact h2 ▸ hsupp x (by rw [hxy_eq]; exact hxy_ne.symm)
    by_cases h3 : z = y; · exact h3 ▸ hsupp y (by rw [hyx_eq]; exact hxy_ne)
    by_cases h4 : z = v; · exact h4 ▸ hvS
    · rw [hf_other z h1 h2 h3 h4] at hz; exact hsupp z hz
  have hset_eq : (S.filter fun z ↦ ν'.val z ≠ z) = insert u (insert v (S.filter fun z ↦ ν.val z ≠ z)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro ⟨hzS, hmz⟩; change f z ≠ z at hmz
      by_cases h1 : z = u; · left; exact h1
      by_cases h4 : z = v; · right; left; exact h4
      right; right; refine ⟨hzS, ?_⟩
      by_cases h2 : z = x; · rw [h2, hxy_eq]; exact hxy_ne.symm
      by_cases h3 : z = y; · rw [h3, hyx_eq]; exact hxy_ne
      · rw [hf_other z h1 h2 h3 h4] at hmz; exact hmz
    · rintro (hz | hz | ⟨hzS, hmz⟩)
      · rw [hz]; exact ⟨huS, by change f u ≠ u; rw [hfu']; exact hux_ne.symm⟩
      · rw [hz]; exact ⟨hvS, by change f v ≠ v; rw [hfv']; exact hvy_ne.symm⟩
      · refine ⟨hzS, ?_⟩; change f z ≠ z
        have h1 : z ≠ u := fun h ↦ hmz (h ▸ hfu)
        have h4 : z ≠ v := fun h ↦ hmz (h ▸ hfv)
        by_cases h2 : z = x; · rw [h2, hfx']; exact hux_ne
        by_cases h3 : z = y; · rw [h3, hfy']; exact hvy_ne
        · rw [hf_other z h1 h2 h3 h4]; exact hmz
  have hv_not : v ∉ S.filter fun z ↦ ν.val z ≠ z := by simp [hfv]
  have hu_not : u ∉ insert v (S.filter fun z ↦ ν.val z ≠ z) := by simp [huv, hfu]
  refine ⟨ν', hacc', hsupp', ?_⟩
  rw [hset_eq, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not]

omit [Fintype α] in
/-- Helper: build an augmented matching from a length-5 augmenting path `u - a' - a - b - b' - v`
where `u, v` are fixed by `ν`, `ν a = a'`, `ν b = b'`, and `u ~ a'`, `a ~ b`, `b' ~ v`. -/
private lemma augment_len5_a2 [DecidableEq α] {G : SimpleGraph α} {S : Finset α}
    (ν : Matching α) (hacc : IsAcceptable G ν) (hsupp : ∀ z, ν.val z ≠ z → z ∈ S)
    {u v a a' b b' : α} (huS : u ∈ S) (hvS : v ∈ S)
    (hfu : ν.val u = u) (hfv : ν.val v = v) (huv : u ≠ v)
    (haa' : ν.val a = a') (haa'_ne : a ≠ a')
    (hbb' : ν.val b = b') (hbb'_ne : b ≠ b')
    (ha_ne_b : a ≠ b) (ha_ne_b' : a ≠ b')
    (hua' : G.Adj u a') (hab : G.Adj a b) (hb'v : G.Adj b' v) :
    ∃ ν' : Matching α, IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z → z ∈ S) ∧
      (S.filter fun z ↦ ν'.val z ≠ z).card = (S.filter fun z ↦ ν.val z ≠ z).card + 2 := by
  have ha'a : ν.val a' = a := by rw [← haa', ν.2 a]
  have hb'b : ν.val b' = b := by rw [← hbb', ν.2 b]
  have hua : u ≠ a := fun h ↦ haa'_ne (by rw [← haa', ← h, hfu])
  have hua'_ne : u ≠ a' := G.ne_of_adj hua'
  have hub : u ≠ b := fun h ↦ hbb'_ne (by rw [← hbb', ← h, hfu])
  have hub' : u ≠ b' := fun h ↦ hbb'_ne (by rw [← hb'b, ← h, hfu])
  have hva : v ≠ a := fun h ↦ haa'_ne (by rw [← haa', ← h, hfv])
  have hva' : v ≠ a' := fun h ↦ haa'_ne (by rw [← ha'a, ← h, hfv])
  have hvb : v ≠ b := fun h ↦ hbb'_ne (by rw [← hbb', ← h, hfv])
  have hvb' : v ≠ b' := (G.ne_of_adj hb'v).symm
  have ha'_ne_b : a' ≠ b := fun h ↦ ha_ne_b' (by rw [← ha'a, h, hbb'])
  have ha'_ne_b' : a' ≠ b' := fun h ↦ ha_ne_b (by rw [← ha'a, h, hb'b])
  let f : α → α := fun z ↦
    if z = u then a'
    else if z = a' then u
    else if z = a then b
    else if z = b then a
    else if z = b' then v
    else if z = v then b'
    else ν.val z
  have hfu' : f u = a' := by simp [f]
  have hfa'' : f a' = u := by simp [f, hua'_ne.symm]
  have hfa' : f a = b := by simp [f, hua.symm, haa'_ne]
  have hfb' : f b = a := by simp [f, hub.symm, ha'_ne_b.symm, ha_ne_b.symm]
  have hfb'' : f b' = v := by simp [f, hub'.symm, ha'_ne_b'.symm, ha_ne_b'.symm, hbb'_ne.symm]
  have hfv' : f v = b' := by simp [f, huv.symm, hva', hva, hvb, hvb']
  have hf_other : ∀ z, z ≠ u → z ≠ a' → z ≠ a → z ≠ b → z ≠ b' → z ≠ v → f z = ν.val z :=
    fun z h1 h2 h3 h4 h5 h6 ↦ by simp [f, h1, h2, h3, h4, h5, h6]
  have hf_inv : Function.Involutive f := by
    intro z
    by_cases h1 : z = u; · rw [h1, hfu', hfa'']
    by_cases h2 : z = a'; · rw [h2, hfa'', hfu']
    by_cases h3 : z = a; · rw [h3, hfa', hfb']
    by_cases h4 : z = b; · rw [h4, hfb', hfa']
    by_cases h5 : z = b'; · rw [h5, hfb'', hfv']
    by_cases h6 : z = v; · rw [h6, hfv', hfb'']
    · have hnz1 : ν.val z ≠ u := fun h ↦ h1 (by rw [← ν.2 z, h, hfu])
      have hnz2 : ν.val z ≠ a' := fun h ↦ h3 (by rw [← ν.2 z, h, ha'a])
      have hnz3 : ν.val z ≠ a := fun h ↦ h2 (by rw [← ν.2 z, h, haa'])
      have hnz4 : ν.val z ≠ b := fun h ↦ h5 (by rw [← ν.2 z, h, hbb'])
      have hnz5 : ν.val z ≠ b' := fun h ↦ h4 (by rw [← ν.2 z, h, hb'b])
      have hnz6 : ν.val z ≠ v := fun h ↦ h6 (by rw [← ν.2 z, h, hfv])
      rw [hf_other z h1 h2 h3 h4 h5 h6, hf_other (ν.val z) hnz1 hnz2 hnz3 hnz4 hnz5 hnz6, ν.2 z]
  let ν' : Matching α := ⟨hf_inv.toPerm f, hf_inv⟩
  have hacc' : IsAcceptable G ν' := by
    intro z; show f z = z ∨ G.Adj z (f z)
    by_cases h1 : z = u; · right; rw [h1, hfu']; exact hua'
    by_cases h2 : z = a'; · right; rw [h2, hfa'']; exact hua'.symm
    by_cases h3 : z = a; · right; rw [h3, hfa']; exact hab
    by_cases h4 : z = b; · right; rw [h4, hfb']; exact hab.symm
    by_cases h5 : z = b'; · right; rw [h5, hfb'']; exact hb'v
    by_cases h6 : z = v; · right; rw [h6, hfv']; exact hb'v.symm
    · rw [hf_other z h1 h2 h3 h4 h5 h6]; exact hacc z
  have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
    intro z hz; change f z ≠ z at hz
    by_cases h1 : z = u; · exact h1 ▸ huS
    by_cases h2 : z = a'; · exact h2 ▸ hsupp a' (by rw [ha'a]; exact haa'_ne)
    by_cases h3 : z = a; · exact h3 ▸ hsupp a (by rw [haa']; exact haa'_ne.symm)
    by_cases h4 : z = b; · exact h4 ▸ hsupp b (by rw [hbb']; exact hbb'_ne.symm)
    by_cases h5 : z = b'; · exact h5 ▸ hsupp b' (by rw [hb'b]; exact hbb'_ne)
    by_cases h6 : z = v; · exact h6 ▸ hvS
    · rw [hf_other z h1 h2 h3 h4 h5 h6] at hz; exact hsupp z hz
  have hset_eq : (S.filter fun z ↦ ν'.val z ≠ z) = insert u (insert v (S.filter fun z ↦ ν.val z ≠ z)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro ⟨hzS, hmz⟩; change f z ≠ z at hmz
      by_cases h1 : z = u; · left; exact h1
      by_cases h6 : z = v; · right; left; exact h6
      right; right; refine ⟨hzS, ?_⟩
      by_cases h2 : z = a'; · rw [h2, ha'a]; exact haa'_ne
      by_cases h3 : z = a; · rw [h3, haa']; exact haa'_ne.symm
      by_cases h4 : z = b; · rw [h4, hbb']; exact hbb'_ne.symm
      by_cases h5 : z = b'; · rw [h5, hb'b]; exact hbb'_ne
      · rw [hf_other z h1 h2 h3 h4 h5 h6] at hmz; exact hmz
    · rintro (hz | hz | ⟨hzS, hmz⟩)
      · rw [hz]; exact ⟨huS, by change f u ≠ u; rw [hfu']; exact hua'_ne.symm⟩
      · rw [hz]; exact ⟨hvS, by change f v ≠ v; rw [hfv']; exact hvb'.symm⟩
      · refine ⟨hzS, ?_⟩; change f z ≠ z
        have h1 : z ≠ u := fun h ↦ hmz (h ▸ hfu)
        have h6 : z ≠ v := fun h ↦ hmz (h ▸ hfv)
        by_cases h2 : z = a'; · rw [h2, hfa'']; exact hua'_ne
        by_cases h3 : z = a; · rw [h3, hfa']; exact ha_ne_b.symm
        by_cases h4 : z = b; · rw [h4, hfb']; exact ha_ne_b
        by_cases h5 : z = b'; · rw [h5, hfb'']; exact hvb'
        · rw [hf_other z h1 h2 h3 h4 h5 h6]; exact hmz
  have hv_not : v ∉ S.filter fun z ↦ ν.val z ≠ z := by simp [hfv]
  have hu_not : u ∉ insert v (S.filter fun z ↦ ν.val z ≠ z) := by simp [huv, hfu]
  refine ⟨ν', hacc', hsupp', ?_⟩
  rw [hset_eq, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not]

/-- **Elementary Sumner dichotomy for `α(G[S]) ≤ 2`.**
Every even-order subset `S` with no independent triple in `G` either admits a perfect matching in
`G[S]` or partitions into two disjoint odd cliques `A ⊔ B` with no edges between `A` and `B`. -/
theorem even_alpha_le_two_dichotomy [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (heven : 2 ∣ S.card)
    (halpha : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
      u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x ↔ x ∈ S) ∨
    (∃ A B : Finset α, A ∪ B = S ∧ Disjoint A B ∧
      ¬ (2 ∣ A.card) ∧ ¬ (2 ∣ B.card) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)) := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ S) ∧
      (S.filter fun x ↦ ν.val x ≠ x).card = m
  have hP0 : P 0 :=
    ⟨emptyMatching α, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, by simp [emptyMatching]⟩
  let mMax := Nat.findGreatest P S.card
  have hmMax_P : P mMax := Nat.findGreatest_spec (Nat.zero_le S.card) hP0
  have hmMax_max : ∀ m, mMax < m → m ≤ S.card → ¬ P m := fun m hgt hle ↦
    Nat.findGreatest_is_greatest hgt hle
  obtain ⟨ν, hacc, hsupp, hcardM⟩ := hmMax_P
  let M : Finset α := S.filter fun x ↦ ν.val x ≠ x
  let W : Finset α := S.filter fun x ↦ ν.val x = x
  have hM_card : M.card = mMax := hcardM
  have hMW_sum : W.card + M.card = S.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ ν.val x = x)
  have hM_eq_univ : M = Finset.univ.filter fun x ↦ ν.val x ≠ x := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsupp x h, h⟩⟩
  have hM_even : 2 ∣ M.card := hM_eq_univ ▸ two_dvd_card_moved_a2 ν
  have hW_even : 2 ∣ W.card := by
    obtain ⟨t, ht⟩ := heven; obtain ⟨r, hr⟩ := hM_even; exact ⟨t - r, by omega⟩
  by_cases hW0 : W.card = 0
  · left
    refine ⟨ν, hacc, fun x ↦ ⟨hsupp x, fun hxS ↦ ?_⟩⟩
    by_contra hfx
    have hxW : x ∈ W := Finset.mem_filter.mpr ⟨hxS, hfx⟩
    have := Finset.card_pos.mpr ⟨x, hxW⟩
    omega
  · right
    -- `W` is independent in `G` (else add an edge to `ν`)
    have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have huS := (Finset.mem_filter.mp hu).1; have hfu := (Finset.mem_filter.mp hu).2
      have hvS := (Finset.mem_filter.mp hv).1; have hfv := (Finset.mem_filter.mp hv).2
      have huv : u ≠ v := G.ne_of_adj hadj
      let e : Matching α := ⟨Equiv.swap u v, fun x ↦ Equiv.swap_apply_self u v x⟩
      have he_acc : IsAcceptable G e := by
        intro z
        by_cases h1 : z = u; · right; rw [h1]; show G.Adj u (Equiv.swap u v u); rw [Equiv.swap_apply_left]; exact hadj
        by_cases h2 : z = v; · right; rw [h2]; show G.Adj v (Equiv.swap u v v); rw [Equiv.swap_apply_right]; exact hadj.symm
        · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hdisj : ∀ z, e.val z ≠ z → ν.val z = z := by
        intro z hz
        by_cases h1 : z = u; · exact h1 ▸ hfu
        by_cases h2 : z = v; · exact h2 ▸ hfv
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
      let ν' := unionDisjoint ν e hdisj
      have hset : (S.filter fun z ↦ ν'.val z ≠ z) = insert u (insert v M) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, M]
        constructor
        · intro ⟨hzS, hmz⟩
          by_cases h1 : z = u; · left; exact h1
          by_cases h2 : z = v; · right; left; exact h2
          right; right; refine ⟨hzS, ?_⟩
          by_contra hf; rw [unionDisjoint_apply_of_fixed hdisj hf] at hmz
          exact hmz (Equiv.swap_apply_of_ne_of_ne h1 h2)
        · rintro (hz | hz | ⟨hzS, hmz⟩)
          · rw [hz]; exact ⟨huS, by rw [unionDisjoint_apply_of_fixed hdisj hfu]; show Equiv.swap u v u ≠ u; rw [Equiv.swap_apply_left]; exact huv.symm⟩
          · rw [hz]; exact ⟨hvS, by rw [unionDisjoint_apply_of_fixed hdisj hfv]; show Equiv.swap u v v ≠ v; rw [Equiv.swap_apply_right]; exact huv⟩
          · exact ⟨hzS, by rw [unionDisjoint_apply_of_moved hdisj hmz]; exact hmz⟩
      have hv_not : v ∉ M := by simp [M, hfv]
      have hu_not : u ∉ insert v M := by simp [M, huv, hfu]
      have hcard' : (S.filter fun z ↦ ν'.val z ≠ z).card = mMax + 2 := by
        rw [hset, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not, hM_card]
      have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
        intro z hz
        by_cases hm : ν.val z ≠ z; · exact hsupp z hm
        · push_neg at hm; rw [unionDisjoint_apply_of_fixed hdisj hm] at hz
          by_cases h1 : z = u; · exact h1 ▸ huS
          by_cases h2 : z = v; · exact h2 ▸ hvS
          exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
      have hleS : mMax + 2 ≤ S.card := by
        have hW_ge2 : 2 ≤ W.card := by obtain ⟨r, hr⟩ := hW_even; omega
        omega
      exact hmMax_max (mMax + 2) (by omega) hleS
        ⟨ν', isAcceptable_unionDisjoint hdisj hacc he_acc, hsupp', hcard'⟩
    -- Since `W` is independent, `|W| ≥ 2` and even, `α ≤ 2` forces `|W| = 2`, say `W = {u, v}`
    have hW_ge2 : 2 ≤ W.card := by obtain ⟨r, hr⟩ := hW_even; omega
    obtain ⟨u, huW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨v, hvW'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huW]; omega :
      0 < (W.erase u).card)
    have ⟨hvu, hvW⟩ := Finset.mem_erase.mp hvW'
    have huv : u ≠ v := hvu.symm
    have huS := (Finset.mem_filter.mp huW).1; have hfu := (Finset.mem_filter.mp huW).2
    have hvS := (Finset.mem_filter.mp hvW).1; have hfv := (Finset.mem_filter.mp hvW).2
    have huv_nadj : ¬ G.Adj u v := hW_indep u huW v hvW
    have hW_eq_pair : ∀ w ∈ W, w = u ∨ w = v := by
      intro w hwW
      by_contra hne; push_neg at hne
      have hwS := (Finset.mem_filter.mp hwW).1
      rcases halpha u huS v hvS w hwS huv hne.1.symm hne.2.symm with h | h | h
      · exact huv_nadj h
      · exact hW_indep u huW w hwW h
      · exact hW_indep v hvW w hwW h
    -- Helper: `ν` preserves `M`
    have hν_M : ∀ x ∈ M, ν.val x ∈ M ∧ ν.val x ≠ x := fun x hx ↦ by
      have hmx := (Finset.mem_filter.mp hx).2
      have hm2 : ν.val (ν.val x) ≠ ν.val x := fun h ↦ hmx (h.symm.trans (ν.2 x))
      exact ⟨Finset.mem_filter.mpr ⟨hsupp _ hm2, hm2⟩, hmx⟩
    -- Claim A: no matched pair `(x, ν x)` has `u ~ x` and `v ~ ν x`
    have hno_cross : ∀ x ∈ M, ¬ (G.Adj u x ∧ G.Adj v (ν.val x)) := by
      intro x hxM ⟨hux, hvy⟩
      have hmx : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
      obtain ⟨ν', hacc', hsupp', hcard'⟩ :=
        augment_len3_a2 ν hacc hsupp huS hvS hfu hfv huv rfl hmx.symm hux hvy
      exact hmMax_max (mMax + 2) (by omega) (by omega) ⟨ν', hacc', hsupp', by omega⟩
    -- Claim B: every `x ∈ M` is adjacent to at least one of `u, v`
    have hadj_uv : ∀ x ∈ M, G.Adj u x ∨ G.Adj v x := by
      intro x hxM
      have hxS := (Finset.mem_filter.mp hxM).1
      have hmx := (Finset.mem_filter.mp hxM).2
      have hux : u ≠ x := fun h ↦ hmx (h ▸ hfu)
      have hvx : v ≠ x := fun h ↦ hmx (h ▸ hfv)
      rcases halpha u huS v hvS x hxS huv hux hvx with h | h | h
      · exact absurd h huv_nadj
      · exact Or.inl h
      · exact Or.inr h
    -- Consequence: for every `x ∈ M`, `u ~ x ↔ u ~ ν x`, and `¬(u ~ x ∧ v ~ x)`
    have hpair_u : ∀ x ∈ M, G.Adj u x → G.Adj u (ν.val x) ∧ ¬ G.Adj v x ∧ ¬ G.Adj v (ν.val x) := by
      intro x hxM hux
      have hvy_n : ¬ G.Adj v (ν.val x) := fun hvy ↦ hno_cross x hxM ⟨hux, hvy⟩
      have huy : G.Adj u (ν.val x) := (hadj_uv (ν.val x) (hν_M x hxM).1).resolve_right hvy_n
      have hvx_n : ¬ G.Adj v x := fun hvx ↦
        hno_cross (ν.val x) (hν_M x hxM).1 ⟨huy, by rw [ν.2 x]; exact hvx⟩
      exact ⟨huy, hvx_n, hvy_n⟩
    -- Partition `S = A ⊔ B`
    let A : Finset α := insert u (M.filter fun x ↦ G.Adj u x)
    let B : Finset α := insert v (M.filter fun x ↦ G.Adj v x)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      rcases Finset.mem_insert.mp hzA with rfl | hzA'
      · rcases Finset.mem_insert.mp hzB with h | hzB'
        · exact huv h
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hzB').1).2 hfu
      · have hzM := (Finset.mem_filter.mp hzA').1
        have huz := (Finset.mem_filter.mp hzA').2
        rcases Finset.mem_insert.mp hzB with rfl | hzB'
        · exact (Finset.mem_filter.mp hzM).2 hfv
        · exact (hpair_u z hzM huz).2.1 (Finset.mem_filter.mp hzB').2
    have hAB_union : A ∪ B = S := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, A, B]
      constructor
      · rintro ((rfl | ⟨hzM, _⟩) | (rfl | ⟨hzM, _⟩))
        · exact huS
        · exact (Finset.mem_filter.mp hzM).1
        · exact hvS
        · exact (Finset.mem_filter.mp hzM).1
      · intro hzS
        by_cases hmz : ν.val z = z
        · rcases hW_eq_pair z (Finset.mem_filter.mpr ⟨hzS, hmz⟩) with rfl | rfl
          · left; left; rfl
          · right; left; rfl
        · have hzM : z ∈ M := Finset.mem_filter.mpr ⟨hzS, hmz⟩
          rcases hadj_uv z hzM with h | h
          · left; right; exact ⟨hzM, h⟩
          · right; right; exact ⟨hzM, h⟩
    -- Helper: parity of `A` and `B` via `ν`-invariance of `M_A` and `M_B`
    have hA_odd : ¬ (2 ∣ A.card) := by
      let MA := M.filter fun x ↦ G.Adj u x
      have hu_not : u ∉ MA := fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 hfu
      have hA_card : A.card = MA.card + 1 := Finset.card_insert_of_notMem hu_not
      have hMA_even : 2 ∣ MA.card := by
        have haux : ∀ (n : ℕ) (T : Finset α), T.card = n →
            (∀ x ∈ T, ν.val x ∈ T ∧ ν.val x ≠ x) → 2 ∣ T.card := by
          intro n; induction n using Nat.strongRecOn with
          | ind n ih =>
            intro T hT hinv
            by_cases hemp : T = ∅
            · rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
            · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have ⟨hmxT, hmx⟩ := hinv x hx
              let T' := (T.erase x).erase (ν.val x)
              have hmx_in : ν.val x ∈ T.erase x := Finset.mem_erase.mpr ⟨hmx, hmxT⟩
              have hT'_card : T'.card + 2 = T.card := by
                rw [Finset.card_erase_of_mem hmx_in, Finset.card_erase_of_mem hx]
                have := Finset.card_pos.mpr ⟨ν.val x, hmx_in⟩
                have := Finset.card_erase_of_mem hx; omega
              have hinv' : ∀ z ∈ T', ν.val z ∈ T' ∧ ν.val z ≠ z := by
                intro z hz; have hz1 := Finset.mem_erase.mp hz; have hz2 := Finset.mem_erase.mp hz1.2
                have ⟨hmzT, hmz⟩ := hinv z hz2.2
                exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ hz2.1 (by rw [← ν.2 z, h, ν.2 x]),
                  Finset.mem_erase.mpr ⟨fun h ↦ hz1.1 (by rw [← ν.2 z, h]), hmzT⟩⟩, hmz⟩
              obtain ⟨r, hr⟩ := ih T'.card (by omega) T' rfl hinv'
              exact ⟨r + 1, by omega⟩
        exact haux MA.card MA rfl (fun x hx ↦ by
          have ⟨hxM, hux⟩ := Finset.mem_filter.mp hx
          exact ⟨Finset.mem_filter.mpr ⟨(hν_M x hxM).1, (hpair_u x hxM hux).1⟩, (hν_M x hxM).2⟩)
      obtain ⟨r, hr⟩ := hMA_even; intro ⟨s, hs⟩; omega
    have hB_odd : ¬ (2 ∣ B.card) := by
      have hcard_sum : A.card + B.card = S.card := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
      obtain ⟨t, ht⟩ := heven
      intro ⟨s, hs⟩
      exact hA_odd ⟨t - s, by omega⟩
    -- No edges between `A` and `B` (else length-5 augmenting path `u - a' - a - b - b' - v`)
    have hno_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact huv_nadj hadj
        · have hbM := (Finset.mem_filter.mp hb').1
          exact (hpair_u b hbM hadj).2.1 (Finset.mem_filter.mp hb').2
      · have ⟨haM, hua⟩ := Finset.mem_filter.mp ha'
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hpair_u a haM hua).2.1 hadj.symm
        · have ⟨hbM, hvb⟩ := Finset.mem_filter.mp hb'
          let a' := ν.val a
          let b' := ν.val b
          have hua' : G.Adj u a' := (hpair_u a haM hua).1
          have hvb' : G.Adj v b' := by
            by_contra hnb'
            have hub' : G.Adj u b' := (hadj_uv b' (hν_M b hbM).1).resolve_right hnb'
            have hnv : ¬ G.Adj v (ν.val b') := (hpair_u b' (hν_M b hbM).1 hub').2.2
            rw [ν.2 b] at hnv; exact hnv hvb
          have ha_ne_b : a ≠ b := G.ne_of_adj hadj
          have ha_ne_b' : a ≠ b' := fun h ↦ by
            have := (hpair_u a haM hua).2.1
            rw [h] at this; exact this hvb'
          obtain ⟨ν', hacc', hsupp', hcard'⟩ :=
            augment_len5_a2 ν hacc hsupp huS hvS hfu hfv huv
              rfl (hν_M a haM).2.symm rfl (hν_M b hbM).2.symm
              ha_ne_b ha_ne_b' hua' hadj hvb'.symm
          exact hmMax_max (mMax + 2) (by omega) (by omega) ⟨ν', hacc', hsupp', by omega⟩
    -- Both `A` and `B` are cliques via `α ≤ 2` and a witness in the other part
    have hA_clq : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → G.Adj a1 a2 := by
      intro a1 ha1 a2 ha2 hne
      have ha1S : a1 ∈ S := hAB_union ▸ Finset.mem_union_left B ha1
      have ha2S : a2 ∈ S := hAB_union ▸ Finset.mem_union_left B ha2
      have hvB : v ∈ B := Finset.mem_insert_self v _
      have h1v : a1 ≠ v := fun h ↦ Finset.disjoint_left.mp hAB_disj (h ▸ ha1) hvB
      have h2v : a2 ≠ v := fun h ↦ Finset.disjoint_left.mp hAB_disj (h ▸ ha2) hvB
      rcases halpha a1 ha1S a2 ha2S v hvS hne h1v h2v with h | h | h
      · exact h
      · exact absurd h (hno_AB a1 ha1 v hvB)
      · exact absurd h (hno_AB a2 ha2 v hvB)
    have hB_clq : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → G.Adj b1 b2 := by
      intro b1 hb1 b2 hb2 hne
      have hb1S : b1 ∈ S := hAB_union ▸ Finset.mem_union_right A hb1
      have hb2S : b2 ∈ S := hAB_union ▸ Finset.mem_union_right A hb2
      have huA : u ∈ A := Finset.mem_insert_self u _
      have h1u : b1 ≠ u := fun h ↦ Finset.disjoint_left.mp hAB_disj huA (h ▸ hb1)
      have h2u : b2 ≠ u := fun h ↦ Finset.disjoint_left.mp hAB_disj huA (h ▸ hb2)
      rcases halpha b1 hb1S b2 hb2S u huS hne h1u h2u with h | h | h
      · exact h
      · exact absurd h.symm (hno_AB u huA b1 hb1)
      · exact absurd h.symm (hno_AB u huA b2 hb2)
    exact ⟨A, B, hAB_union, hAB_disj, hA_odd, hB_odd, hA_clq, hB_clq, hno_AB⟩

/-- **Sumner's theorem for `α(G) ≤ 2`:** every connected even-order graph with `α(G) ≤ 2`
admits a perfect matching. -/
theorem exists_pm_of_connected_even_alpha_le_two {G : SimpleGraph α}
    (hconn : G.Connected) (heven : 2 ∣ Fintype.card α)
    (halpha : ∀ u v w : α, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x := by
  classical
  rcases even_alpha_le_two_dichotomy (G := G) Finset.univ
      (by simpa using heven) (fun u _ v _ w _ h1 h2 h3 ↦ halpha u v w h1 h2 h3) with
    ⟨ν, hacc, hsupp⟩ | ⟨A, B, hAB, hAB_disj, hA_odd, hB_odd, _, _, hno_AB⟩
  · exact ⟨ν, hacc, fun x ↦ (hsupp x).mpr (Finset.mem_univ x)⟩
  · exfalso
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by
      by_contra h; push_neg at h; have : A.card = 0 := by omega
      exact hA_odd (by rw [this]; exact ⟨0, rfl⟩))
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by
      by_contra h; push_neg at h; have : B.card = 0 := by omega
      exact hB_odd (by rw [this]; exact ⟨0, rfl⟩))
    obtain ⟨a, ha⟩ := hA_ne
    obtain ⟨b, hb⟩ := hB_ne
    obtain ⟨p⟩ := hconn a b
    have hstay : ∀ {x y : α} (w : G.Walk x y), x ∈ A → y ∈ A := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons u v z huv w ih =>
        intro huA
        have hvA : v ∈ A := by
          have hv_mem : v ∈ A ∪ B := hAB ▸ Finset.mem_univ v
          rcases Finset.mem_union.mp hv_mem with h | hvB
          · exact h
          · exact absurd huv (hno_AB u huA v hvB)
        exact ih hvA
    exact Finset.disjoint_left.mp hAB_disj (hstay p ha) hb

/-- Helper: given an odd clique `C` (`|C| ≥ 1`) with an external common non-neighbor `w`, if `G` has
no degree-`2 * k` `K_3 ⊔ K_1`, then there is an acceptable matching `ν` supported on `C` leaving at
most one vertex uncovered, and that vertex is either the sole vertex of `C` or has degree `< 2 * k`. -/
private lemma match_odd_clique_except_lowDeg [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ}
    (hnoClaw : ¬ ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k)
    (C : Finset α) (hC_odd : ¬ (2 ∣ C.card))
    (hC_clq : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)
    (w : α) (hw_nadj : ∀ a ∈ C, ¬ G.Adj a w) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ C) ∧
      (∀ x ∈ C, ν.val x = x → G.degree x = 2 * k → ∀ y ∈ C, ¬ G.Adj x y) := by
  by_cases hC1 : C.card ≤ 1
  · refine ⟨emptyMatching α, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, ?_⟩
    intro x hx _ _ y hy hadj
    have hxy : x ≠ y := G.ne_of_adj hadj
    have h2 : 2 ≤ C.card := by
      have hsub : ({x, y} : Finset α) ⊆ C := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at this; exact this
    omega
  · have hC3 : 3 ≤ C.card := by
      by_contra hlt; push_neg at hlt
      have hC2 : C.card = 2 := by omega
      exact hC_odd ⟨1, by omega⟩
    have hex_low : ∃ x0 ∈ C, G.degree x0 ≠ 2 * k := by
      by_contra hall; push_neg at hall
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega :
        0 < (C.erase a).card)
      have ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
      obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega :
        0 < ((C.erase a).erase b).card)
      have ⟨hcb, hc1⟩ := Finset.mem_erase.mp hc'
      have ⟨hca, hc⟩ := Finset.mem_erase.mp hc1
      have haw : a ≠ w := fun h ↦ by
        have hwa : ¬ G.Adj a w := hw_nadj a ha
        have hab := hC_clq a ha b hb hba.symm
        exact hw_nadj b hb (h ▸ hab.symm)
      have hbw : b ≠ w := fun h ↦ by
        have hab := hC_clq a ha b hb hba.symm
        exact hw_nadj a ha (h ▸ hab)
      have hcw : c ≠ w := fun h ↦ by
        have hac := hC_clq a ha c hc hca.symm
        exact hw_nadj a ha (h ▸ hac)
      exact hnoClaw ⟨a, b, c, w, hba.symm, hca.symm, haw, hcb.symm, hbw, hcw,
        hC_clq a ha b hb hba.symm, hC_clq a ha c hc hca.symm, hC_clq b hb c hc hcb.symm,
        hw_nadj a ha, hw_nadj b hb, hw_nadj c hc, hall a ha, hall b hb, hall c hc⟩
    obtain ⟨x0, hx0C, hx0_deg⟩ := hex_low
    let C' := C.erase x0
    have hC'_even : 2 ∣ C'.card := by
      have hcard : C'.card = C.card - 1 := Finset.card_erase_of_mem hx0C
      have hmod : C.card % 2 = 1 := by
        by_contra h; exact hC_odd ⟨C.card / 2, by omega⟩
      exact ⟨C'.card / 2, by omega⟩
    obtain ⟨m, hm⟩ := hC'_even
    obtain ⟨ν, hacc, hsupp⟩ := exists_clique_pm_a2 m C' hm
      (fun a ha b hb hne ↦ hC_clq a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne)
    refine ⟨ν, hacc, fun x hx ↦ Finset.mem_of_mem_erase ((hsupp x).mp hx), ?_⟩
    intro x hxC hfx hdegx
    have hxx0 : x = x0 := by
      by_contra hne
      exact (hsupp x).mpr (Finset.mem_erase.mpr ⟨hne, hxC⟩) hfx
    exact absurd (hxx0 ▸ hdegx) hx0_deg

/-- **Theorem 32(1) (`GraphBound` form).** Every even-order finite simple graph `G` with
`Δ(G) ≤ 2 * k`, `α(G) ≤ 2`, and no `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices
all have degree `2 * k` satisfies `GraphBound G k` (with no minimum-degree hypothesis). -/
theorem graphBound_of_even_alpha_le_two_no_maxDeg_claw {G : SimpleGraph α} [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card α) {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (halpha : ∀ u v w : α, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w)
    (hnoClaw : ¬ ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ0, hmax⟩ := exists_max_good_matching G p k
  let U : Finset α := Finset.univ.filter fun x ↦ μ0.val x = x
  have hU_even : 2 ∣ U.card := by
    obtain ⟨t, ht⟩ := heven
    obtain ⟨r, hr⟩ := two_dvd_card_moved_a2 μ0
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun x ↦ μ0.val x = x)
    simp only [Finset.card_univ] at h1
    change U.card + (Finset.univ.filter fun x ↦ μ0.val x ≠ x).card = Fintype.card α at h1
    exact ⟨t - r, by omega⟩
  rcases even_alpha_le_two_dichotomy (G := G) U hU_even
      (fun u _ v _ w _ h1 h2 h3 ↦ halpha u v w h1 h2 h3) with
    ⟨ν, hacc, hsupp⟩ | ⟨A, B, hAB, hAB_disj, hA_odd, hB_odd, hA_clq, hB_clq, hno_AB⟩
  · have hdisj : ∀ x, ν.val x ≠ x → μ0.val x = x := fun x hx ↦
      (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    have hcov : ∀ u, μ0.val u = u → ν.val u = u → G.degree u = 2 * k →
        ∀ v, μ0.val v = v → ¬G.Adj u v := fun u hfu hνu _ _ _ _ ↦
      ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)) hνu
    exact ⟨unionDisjoint μ0 ν hdisj,
      isKStable_union_of_covers_highDeg p hdeg hmax hacc hdisj hcov⟩
  · have hA_ne : A.Nonempty := Finset.card_pos.mp (by
      by_contra h; push_neg at h; exact hA_odd ⟨0, by omega⟩)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by
      by_contra h; push_neg at h; exact hB_odd ⟨0, by omega⟩)
    obtain ⟨a0, ha0⟩ := hA_ne
    obtain ⟨b0, hb0⟩ := hB_ne
    obtain ⟨νA, haccA, hsuppA, hcovA⟩ :=
      match_odd_clique_except_lowDeg hnoClaw A hA_odd hA_clq b0 (fun a ha ↦ hno_AB a ha b0 hb0)
    obtain ⟨νB, haccB, hsuppB, hcovB⟩ :=
      match_odd_clique_except_lowDeg hnoClaw B hB_odd hB_clq a0 (fun b hb h ↦ hno_AB a0 ha0 b hb h.symm)
    have hdisjAB : ∀ x, νB.val x ≠ x → νA.val x = x := fun x hx ↦ by
      by_contra hA
      exact Finset.disjoint_left.mp hAB_disj (hsuppA x hA) (hsuppB x hx)
    let ν := unionDisjoint νA νB hdisjAB
    have hν_acc : IsAcceptable G ν := isAcceptable_unionDisjoint hdisjAB haccA haccB
    have hν_disj0 : ∀ x, ν.val x ≠ x → μ0.val x = x := by
      intro x hx
      have hxU : x ∈ U := by
        rw [← hAB]
        by_cases h1 : νA.val x ≠ x
        · exact Finset.mem_union_left B (hsuppA x h1)
        · push_neg at h1; rw [unionDisjoint_apply_of_fixed hdisjAB h1] at hx
          exact Finset.mem_union_right A (hsuppB x hx)
      exact (Finset.mem_filter.mp hxU).2
    have hν_cov : ∀ u, μ0.val u = u → ν.val u = u → G.degree u = 2 * k →
        ∀ v, μ0.val v = v → ¬G.Adj u v := by
      intro u hfu hνu hdegu v hfv hadj
      have huU : u ∈ A ∪ B := hAB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
      have hvU : v ∈ A ∪ B := hAB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩
      have hνAu : νA.val u = u := by
        by_contra hm; rw [unionDisjoint_apply_of_moved hdisjAB hm] at hνu; exact hm hνu
      have hνBu : νB.val u = u := by
        rw [unionDisjoint_apply_of_fixed hdisjAB hνAu] at hνu; exact hνu
      rcases Finset.mem_union.mp huU with huA | huB
      · rcases Finset.mem_union.mp hvU with hvA | hvB
        · exact hcovA u huA hνAu hdegu v hvA hadj
        · exact hno_AB u huA v hvB hadj
      · rcases Finset.mem_union.mp hvU with hvA | hvB
        · exact hno_AB v hvA u huB hadj.symm
        · exact hcovB u huB hνBu hdegu v hvB hadj
    exact ⟨unionDisjoint μ0 ν hν_disj0,
      isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hν_disj0 hν_cov⟩

/-- **Theorem 32(1) (`graphThreshold` form): even-order `α(G) ≤ 2` without max-degree `K_3 ⊔ K_1`.** -/
theorem graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw {G : SimpleGraph α}
    [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (halpha : ∀ u v w : α, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w)
    (hnoClaw : ¬ ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_alpha_le_two_no_maxDeg_claw heven hdeg halpha hnoClaw)

/-- **Theorem 32(2): even-order co-bipartite graphs without max-degree `K_3 ⊔ K_1`.** -/
theorem graphThreshold_le_of_even_coBipartite_no_maxDeg_claw {G : SimpleGraph α}
    [DecidableRel G.Adj]
    (side : α → Bool)
    (hcliq : ∀ u v, side u = side v → u ≠ v → G.Adj u v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hnoClaw : ¬ ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw heven hk hdeg ?_ hnoClaw
  intro u v w huv huw hvw
  cases hsu : side u <;> cases hsv : side v <;> cases hsw : side w
  · exact Or.inl (hcliq u v (by rw [hsu, hsv]) huv)
  · exact Or.inl (hcliq u v (by rw [hsu, hsv]) huv)
  · exact Or.inr (Or.inl (hcliq u w (by rw [hsu, hsw]) huw))
  · exact Or.inr (Or.inr (hcliq v w (by rw [hsv, hsw]) hvw))
  · exact Or.inr (Or.inr (hcliq v w (by rw [hsv, hsw]) hvw))
  · exact Or.inr (Or.inl (hcliq u w (by rw [hsu, hsw]) huw))
  · exact Or.inl (hcliq u v (by rw [hsu, hsv]) huv)
  · exact Or.inl (hcliq u v (by rw [hsu, hsv]) huv)

/-- **Theorem 32(3): every disconnected graph (even or odd order) with `α(G) ≤ 2` and `Δ(G) ≤ 2 * k`
satisfies `K(G) ≤ k` for every `k ≥ 3`** (sharp at `k = 1` via `K_3 ⊔ K_3` and `k = 2` via
`K_5 ⊔ K_5`). -/
theorem graphThreshold_le_of_disconnected_alpha_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    (hdisconn : ¬ G.Connected)
    (halpha : ∀ u v w : α, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w)
    {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    graphThreshold G ≤ k := by
  classical
  by_cases hne : IsEmpty α
  · have h1 : graphThreshold G ≤ 1 := graphThreshold_le Nat.zero_lt_one fun p ↦
      ⟨emptyMatching α, isAcceptable_emptyMatching G, fun i ↦ hne.elim i⟩
    omega
  · rw [not_isEmpty_iff] at hne
    haveI : Nonempty α := hne
    obtain ⟨v0⟩ := hne
    have hnot_all : ¬ ∀ u : α, G.Reachable v0 u := by
      intro hall
      exact hdisconn ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
    push_neg at hnot_all
    obtain ⟨w0, hw0_nr⟩ := hnot_all
    let C : α → Prop := fun u ↦ G.Reachable v0 u
    have hno_cross : ∀ u v, C u → ¬ C v → ¬ G.Adj u v := fun u v hu hv hadj ↦
      hv (hu.trans hadj.reachable)
    have hC_clq : ∀ u v, C u → C v → u ≠ v → G.Adj u v := fun u v hu hv huv ↦ by
      have huw : u ≠ w0 := fun h ↦ hw0_nr (h ▸ hu)
      have hvw : v ≠ w0 := fun h ↦ hw0_nr (h ▸ hv)
      rcases halpha u v w0 huv huw hvw with h | h | h
      · exact h
      · exact absurd h (hno_cross u w0 hu hw0_nr)
      · exact absurd h (hno_cross v w0 hv hw0_nr)
    have hNC_clq : ∀ u v, ¬ C u → ¬ C v → u ≠ v → G.Adj u v := fun u v hu hv huv ↦ by
      have hv0u : v0 ≠ u := fun h ↦ hu (h ▸ SimpleGraph.Reachable.refl v0)
      have hv0v : v0 ≠ v := fun h ↦ hv (h ▸ SimpleGraph.Reachable.refl v0)
      rcases halpha u v v0 huv hv0u.symm hv0v.symm with h | h | h
      · exact h
      · exact absurd h.symm (hno_cross v0 u (SimpleGraph.Reachable.refl v0) hu)
      · exact absurd h.symm (hno_cross v0 v (SimpleGraph.Reachable.refl v0) hv)
    -- Bound sizes of `C` and `¬ C` by `2 * k + 1`
    let FC : Finset α := Finset.univ.filter C
    let FNC : Finset α := Finset.univ.filter fun u ↦ ¬ C u
    have hFC_le : FC.card ≤ 2 * k + 1 := by
      have hv0_mem : v0 ∈ FC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v0⟩
      have hsub : FC.erase v0 ⊆ G.neighborFinset v0 := by
        intro u hu
        have ⟨hne', huFC⟩ := Finset.mem_erase.mp hu
        exact (SimpleGraph.mem_neighborFinset G v0 u).mpr
          (hC_clq v0 u (SimpleGraph.Reachable.refl v0) (Finset.mem_filter.mp huFC).2 hne'.symm)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv0_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg v0; omega
    have hFNC_le : FNC.card ≤ 2 * k + 1 := by
      have hw0_mem : w0 ∈ FNC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_nr⟩
      have hsub : FNC.erase w0 ⊆ G.neighborFinset w0 := by
        intro u hu
        have ⟨hne', huFNC⟩ := Finset.mem_erase.mp hu
        exact (SimpleGraph.mem_neighborFinset G w0 u).mpr
          (hNC_clq w0 u hw0_nr (Finset.mem_filter.mp huFNC).2 hne'.symm)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw0_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg w0; omega
    -- Injective graph homomorphism `G ↪ disjointUnion K_{2k+1} K_{2k+1}`
    have hcardC : Fintype.card {u // C u} ≤ 2 * k + 1 := by
      simpa [FC, Fintype.card_subtype] using hFC_le
    have hcardNC : Fintype.card {u // ¬ C u} ≤ 2 * k + 1 := by
      simpa [FNC, Fintype.card_subtype] using hFNC_le
    let eC : {u // C u} ↪ Fin (2 * k + 1) :=
      (Fintype.equivFin {u // C u}).toEmbedding.trans (Fin.castLEEmb hcardC)
    let eNC : {u // ¬ C u} ↪ Fin (2 * k + 1) :=
      (Fintype.equivFin {u // ¬ C u}).toEmbedding.trans (Fin.castLEEmb hcardNC)
    let f : α → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) :=
      fun u ↦ if h : C u then Sum.inl (eC ⟨u, h⟩) else Sum.inr (eNC ⟨u, h⟩)
    have hf_inj : Function.Injective f := by
      intro u v huv
      dsimp only [f] at huv
      by_cases hu : C u <;> by_cases hv : C v <;> simp only [hu, hv, ↓reduceDIte] at huv
      · exact congrArg Subtype.val (eC.injective (Sum.inl.inj huv))
      · exact absurd huv Sum.inl_ne_inr
      · exact absurd huv Sum.inr_ne_inl
      · exact congrArg Subtype.val (eNC.injective (Sum.inr.inj huv))
    have hf_adj : ∀ u v, G.Adj u v →
        (disjointUnion (⊤ : SimpleGraph (Fin (2 * k + 1)))
          (⊤ : SimpleGraph (Fin (2 * k + 1)))).Adj (f u) (f v) := by
      intro u v hadj
      dsimp only [f]
      by_cases hu : C u <;> by_cases hv : C v <;> simp only [hu, hv, ↓reduceDIte]
      · simp only [disjointUnion, SimpleGraph.top_adj, ne_eq]
        intro heq
        exact G.ne_of_adj hadj (congrArg Subtype.val (eC.injective heq))
      · exact absurd hadj (hno_cross u v hu hv)
      · exact absurd hadj.symm (hno_cross v u hv hu)
      · simp only [disjointUnion, SimpleGraph.top_adj, ne_eq]
        intro heq
        exact G.ne_of_adj hadj (congrArg Subtype.val (eNC.injective heq))
    have hK_bound : GraphBound (⊤ : SimpleGraph (Fin (2 * k + 1))) k := by
      have hth : graphThreshold (⊤ : SimpleGraph (Fin (2 * k + 1))) ≤ k := by
        rw [graphThreshold_top_eq (by omega)]
        split_ifs <;> omega
      intro p
      obtain ⟨μ, hμ⟩ := (graphThreshold_spec (⊤ : SimpleGraph (Fin (2 * k + 1)))).2 p
      exact ⟨μ, hμ.1, fun i j ⟨ha, hne, h1, h2⟩ ↦ hμ.2 i j ⟨ha, hne, by omega, by omega⟩⟩
    exact graphThreshold_le (by omega)
      (GraphBound.of_injective f hf_inj hf_adj (GraphBound.disjointUnion hK_bound hK_bound))

end EvenAlphaTwo

end Roommates
