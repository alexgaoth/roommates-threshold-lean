import RoommatesGraph.MaxDegBound
import RoommatesGraph.EvenDense5
import RoommatesGraph.CompleteLower
import RoommatesGraph.Mono
import Mathlib.Data.Finset.Card

/-!
# Degree-`≥ k` core theorems and split-graph bounds (Theorem 33)

Every vertex `w` with `G.degree w < k` satisfies `p.rank w w = G.degree w + 1 ≤ k`, so `w` can
never participate in a `k`-blocking pair even when unmatched or matched to any neighbor. Using
this `< k`-immunity together with a one-edge swap into the high-degree core
`H = {v | k ≤ G.degree v}`, we prove five pure end-statement threshold bounds:

* `Roommates.graphBound_of_core_nonAdj_le_one` /
  `Roommates.graphThreshold_le_of_core_nonAdj_le_one`:
  for `k ≥ 1` and `Δ(G) ≤ 2 * k`, if `H = {v | k ≤ G.degree v}` has `|H| ≤ 2 * k` and every
  `u ∈ H` has at most one non-neighbor in `H`, then `K(G) ≤ k`.
* `Roommates.graphThreshold_le_of_core_clique`:
  specialization when `H` is a clique of size `≤ 2 * k` (`k ≥ 1`).
* `Roommates.graphThreshold_le_of_core_clique_of_three_le`:
  unconditional `k ≥ 3` core-clique theorem (no bound on `|H|`; sharp at `k = 1` via `K_3` and
  `k = 2` via `K_5`).
* `Roommates.graphThreshold_le_of_split_small_indep_deg`:
  split graphs `V = C ⊔ I` (`C` clique, `I` independent) with `Δ(G) ≤ 2 * k`, `|C| ≤ 2 * k`, and
  `d_G(y) < k` for every `y ∈ I` satisfy `K(G) ≤ k` (all `k ≥ 1`, arbitrary order `|V|`).
* `Roommates.graphThreshold_le_of_split_clique_le_add_one`:
  split graphs `V = C ⊔ I` with `k ≥ 2`, `Δ(G) ≤ 2 * k`, and `|C| ≤ k + 1` (no degree bound on
  `I`, arbitrary order `|V|`) satisfy `K(G) ≤ k` (sharp at `k = 1` via `K_3`).
-/

namespace Roommates

section CoreClique

variable {α : Type*} [Fintype α]

/-- Single-edge matching swapping `a` and `b`, fixing all other vertices. -/
private def mkEdgeCC [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma mkEdgeCC_acc [DecidableEq α] {G : SimpleGraph α} {a b : α} (hab : G.Adj a b) :
    IsAcceptable G (mkEdgeCC a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; simp [mkEdgeCC, hab]
  · by_cases hxb : x = b
    · subst hxb; right; simp [mkEdgeCC, hab.symm]
    · left; simp [mkEdgeCC, Equiv.swap_apply_of_ne_of_ne hxa hxb]

omit [Fintype α] in
/-- Two-edge matching on 4 distinct vertices `{p, q, r, s}` matching `(p, q)` and `(r, s)`. -/
private lemma mkTwoEdgesCC [DecidableEq α] {G : SimpleGraph α}
    {p q r s : α} (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    ∃ ν : Matching α, IsAcceptable G ν ∧
      (∀ x, ν.val x ≠ x → x = p ∨ x = q ∨ x = r ∨ x = s) ∧
      (ν.val p ≠ p ∧ ν.val q ≠ q ∧ ν.val r ≠ r ∧ ν.val s ≠ s) := by
  have hpq_ne : p ≠ q := G.ne_of_adj hpq
  have hrs_ne : r ≠ s := G.ne_of_adj hrs
  have hdisj : ∀ x, (mkEdgeCC r s).val x ≠ x → (mkEdgeCC p q).val x = x := by
    intro x hx
    have hxr : x = r ∨ x = s := by
      by_contra hne; push_neg at hne
      exact hx (Equiv.swap_apply_of_ne_of_ne hne.1 hne.2)
    rcases hxr with rfl | rfl
    · exact Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm
    · exact Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm
  refine ⟨unionDisjoint (mkEdgeCC p q) (mkEdgeCC r s) hdisj,
    isAcceptable_unionDisjoint hdisj (mkEdgeCC_acc hpq) (mkEdgeCC_acc hrs), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h1 : (mkEdgeCC p q).val x = x
    · rw [unionDisjoint_apply_of_fixed hdisj h1] at hx
      by_cases hxr : x = r
      · exact Or.inr (Or.inr (Or.inl hxr))
      · by_cases hxs : x = s
        · exact Or.inr (Or.inr (Or.inr hxs))
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxr hxs) hx
    · by_cases hxp : x = p
      · exact Or.inl hxp
      · by_cases hxq : x = q
        · exact Or.inr (Or.inl hxq)
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxp hxq) h1
  · have hm : (mkEdgeCC p q).val p ≠ p := by simp [mkEdgeCC]; exact hpq_ne.symm
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact hm
  · have hm : (mkEdgeCC p q).val q ≠ q := by simp [mkEdgeCC]; exact hpq_ne
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact hm
  · rw [unionDisjoint_apply_of_fixed hdisj (Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm)]
    simp [mkEdgeCC]; exact hrs_ne.symm
  · rw [unionDisjoint_apply_of_fixed hdisj (Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm)]
    simp [mkEdgeCC]; exact hrs_ne

/-- Delete one matched edge `{x, μ₀ x}` from a matching `μ₀`. -/
private def delEdgeCC [DecidableEq α] (μ₀ : Matching α) (x : α) : Matching α :=
  let f : α → α := fun z ↦ if z = x ∨ z = μ₀.val x then z else μ₀.val z
  have hinv : ∀ z, f (f z) = z := by
    intro z
    dsimp only [f]
    by_cases hz : z = x ∨ z = μ₀.val x
    · simp [hz]
    · push_neg at hz
      have h1 : μ₀.val z ≠ x := fun h ↦ hz.2 (by rw [← h, μ₀.2 z])
      have h2 : μ₀.val z ≠ μ₀.val x := fun h ↦ hz.1 (by
        have := congrArg μ₀.val h; simpa [μ₀.2] using this)
      simp [hz.1, hz.2, h1, h2, μ₀.2 z]
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

omit [Fintype α] in
private lemma delEdgeCC_apply_left [DecidableEq α] (μ₀ : Matching α) (x : α) :
    (delEdgeCC μ₀ x).val x = x := by
  simp [delEdgeCC]

omit [Fintype α] in
private lemma delEdgeCC_apply_right [DecidableEq α] (μ₀ : Matching α) (x : α) :
    (delEdgeCC μ₀ x).val (μ₀.val x) = μ₀.val x := by
  simp [delEdgeCC]

omit [Fintype α] in
private lemma delEdgeCC_apply_other [DecidableEq α] (μ₀ : Matching α) {x z : α}
    (hzx : z ≠ x) (hzmx : z ≠ μ₀.val x) :
    (delEdgeCC μ₀ x).val z = μ₀.val z := by
  simp [delEdgeCC, hzx, hzmx]

omit [Fintype α] in
private lemma delEdgeCC_acc [DecidableEq α] {G : SimpleGraph α} {μ₀ : Matching α}
    (hacc : IsAcceptable G μ₀) (x : α) : IsAcceptable G (delEdgeCC μ₀ x) := by
  intro z
  by_cases hz : z = x ∨ z = μ₀.val x
  · rcases hz with rfl | rfl
    · left; exact delEdgeCC_apply_left μ₀ z
    · left; exact delEdgeCC_apply_right μ₀ x
  · push_neg at hz
    rw [delEdgeCC_apply_other μ₀ hz.1 hz.2]
    exact hacc z

/-- Any vertex `w` with `G.degree w < k` has `p.rank w (μ.val w) ≤ k` for every acceptable
matching `μ`, so `w` can never be a `k`-blocking endpoint (whether matched or unmatched). -/
private lemma rank_le_of_deg_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ : Matching α} (hacc : IsAcceptable G μ)
    {w : α} (hw : G.degree w < k) :
    p.rank w (μ.val w) ≤ k := by
  rcases hacc w with hfix | hadj
  · rw [hfix, p.rank_self]; omega
  · have := p.rank_le w (μ.val w) hadj; omega

omit [Fintype α] in
/-- Every even-size finset `S` with `|S| ≠ 2` in which every vertex has at most one non-neighbor
in `S` admits a perfect matching inside `S`. -/
private lemma exists_pm_of_nonAdj_le_one [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (heven : 2 ∣ S.card) (hne2 : S.card ≠ 2)
    (hco : ∀ u ∈ S, (S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card ≤ 1) :
    ∃ ν : Matching α, IsAcceptable G ν ∧
      (∀ x, ν.val x ≠ x → x ∈ S) ∧ (∀ x ∈ S, ν.val x ≠ x) := by
  have haux : ∀ (n : ℕ) (T : Finset α), T.card = n → 2 ∣ n → n ≠ 2 →
      (∀ u ∈ T, (T.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card ≤ 1) →
      ∃ ν : Matching α, IsAcceptable G ν ∧
        (∀ x, ν.val x ≠ x → x ∈ T) ∧ (∀ x ∈ T, ν.val x ≠ x) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T hcard hev hn2 hcoT
      by_cases h0 : n = 0
      · have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hT
        exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h,
          fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
      · by_cases h4 : n = 4
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hpair4 : ∀ b ∈ T, b ≠ a → ∀ c d : α, c ≠ d →
              (T.erase a).erase b = {c, d} →
              (∀ x ∈ T, x = a ∨ x = b ∨ x = c ∨ x = d) := by
            intro b hb hba c d hcd hR x hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · have hxR : x ∈ (T.erase a).erase b :=
                  Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
                rw [hR] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
                rcases hxR with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
          by_cases hnon : ∃ b ∈ T, b ≠ a ∧ ¬ G.Adj a b
          · obtain ⟨b, hb, hba, hnab⟩ := hnon
            let R := (T.erase a).erase b
            have hb_in : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
            have hRcard : R.card = 2 := by
              rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha]; omega
            obtain ⟨c, d, hcd, hR⟩ := Finset.card_eq_two.mp hRcard
            have hcR : c ∈ R := by rw [hR]; simp
            have hdR : d ∈ R := by rw [hR]; simp
            have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcR)
            have hdT : d ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdR)
            have hcb : c ≠ b := (Finset.mem_erase.mp hcR).1
            have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcR).2).1
            have hdb : d ≠ b := (Finset.mem_erase.mp hdR).1
            have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hdR).2).1
            have hac : G.Adj a c := by
              by_contra hnac
              have h2 : ({b, c} : Finset α) ⊆ T.filter fun v ↦ v ≠ a ∧ ¬ G.Adj a v := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hb, hba, hnab⟩
                · exact Finset.mem_filter.mpr ⟨hcT, hca, hnac⟩
              have hcard2 := Finset.card_le_card h2
              rw [Finset.card_pair hcb.symm] at hcard2
              have := hcoT a ha; omega
            have hbd : G.Adj b d := by
              by_contra hnbd
              have h2 : ({a, d} : Finset α) ⊆ T.filter fun v ↦ v ≠ b ∧ ¬ G.Adj b v := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨ha, hba.symm, fun h ↦ hnab h.symm⟩
                · exact Finset.mem_filter.mpr ⟨hdT, hdb, hnbd⟩
              have hcard2 := Finset.card_le_card h2
              rw [Finset.card_pair hda.symm] at hcard2
              have := hcoT b hb; omega
            obtain ⟨ν, hacc, hsup, ha', hc', hb', hd'⟩ :=
              mkTwoEdgesCC hac hbd hba.symm hda.symm hcb hcd
            refine ⟨ν, hacc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
            · rcases hsup x hx with rfl | rfl | rfl | rfl
              exacts [ha, hcT, hb, hdT]
            · rcases hpair4 b hb hba c d hcd hR x hx with rfl | rfl | rfl | rfl
              exacts [ha', hb', hc', hd']
          · push_neg at hnon
            obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
            have ⟨hba, hb⟩ := Finset.mem_erase.mp hb_er
            let R := (T.erase a).erase b
            have hRcard : R.card = 2 := by
              rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]; omega
            obtain ⟨c, d, hcd, hR⟩ := Finset.card_eq_two.mp hRcard
            have hcR : c ∈ R := by rw [hR]; simp
            have hdR : d ∈ R := by rw [hR]; simp
            have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcR)
            have hdT : d ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdR)
            have hcb : c ≠ b := (Finset.mem_erase.mp hcR).1
            have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcR).2).1
            have hdb : d ≠ b := (Finset.mem_erase.mp hdR).1
            have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hdR).2).1
            have hab : G.Adj a b := hnon b hb hba
            have hac : G.Adj a c := hnon c hcT hca
            by_cases hcd_adj : G.Adj c d
            · obtain ⟨ν, hacc, hsup, ha', hb', hc', hd'⟩ :=
                mkTwoEdgesCC hab hcd_adj hca.symm hda.symm hcb.symm hdb.symm
              refine ⟨ν, hacc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
              · rcases hsup x hx with rfl | rfl | rfl | rfl
                exacts [ha, hb, hcT, hdT]
              · rcases hpair4 b hb hba c d hcd hR x hx with rfl | rfl | rfl | rfl
                exacts [ha', hb', hc', hd']
            · have hbd : G.Adj b d := by
                by_contra hnbd
                have h2 : ({b, c} : Finset α) ⊆ T.filter fun v ↦ v ≠ d ∧ ¬ G.Adj d v := by
                  intro v hv
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hb, hdb.symm, fun h ↦ hnbd h.symm⟩
                  · exact Finset.mem_filter.mpr ⟨hcT, hcd, fun h ↦ hcd_adj h.symm⟩
                have hcard2 := Finset.card_le_card h2
                rw [Finset.card_pair hcb.symm] at hcard2
                have := hcoT d hdT; omega
              obtain ⟨ν, hacc, hsup, ha', hc', hb', hd'⟩ :=
                mkTwoEdgesCC hac hbd hba.symm hda.symm hcb hcd
              refine ⟨ν, hacc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
              · rcases hsup x hx with rfl | rfl | rfl | rfl
                exacts [ha, hcT, hb, hdT]
              · rcases hpair4 b hb hba c d hcd hR x hx with rfl | rfl | rfl | rfl
                exacts [ha', hb', hc', hd']
        · have hge6 : 6 ≤ n := by omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hadj_ex : ∃ v ∈ T, G.Adj u v := by
            have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := T.erase u)
              (p := fun v ↦ G.Adj u v)
            have hnon_le : ((T.erase u).filter fun v ↦ ¬ G.Adj u v).card ≤ 1 := by
              have hsub : (T.erase u).filter (fun v ↦ ¬ G.Adj u v) ⊆
                  T.filter (fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
                intro v hv
                have ⟨hv_er, hna⟩ := Finset.mem_filter.mp hv
                have ⟨hvu, hvT⟩ := Finset.mem_erase.mp hv_er
                exact Finset.mem_filter.mpr ⟨hvT, hvu, hna⟩
              exact (Finset.card_le_card hsub).trans (hcoT u hu)
            rw [Finset.card_erase_of_mem hu] at h1
            have hpos : 0 < ((T.erase u).filter fun v ↦ G.Adj u v).card := by omega
            obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
            have ⟨hv_er, huv⟩ := Finset.mem_filter.mp hv
            exact ⟨v, Finset.mem_of_mem_erase hv_er, huv⟩
          obtain ⟨v, hv, huv⟩ := hadj_ex
          have huv_ne : u ≠ v := G.ne_of_adj huv
          let T' := (T.erase u).erase v
          have hv_in : v ∈ T.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hv⟩
          have hT'_card : T'.card = n - 2 := by
            rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu]; omega
          have hcoT' : ∀ w ∈ T', (T'.filter fun z ↦ z ≠ w ∧ ¬ G.Adj w z).card ≤ 1 := by
            intro w hw
            have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
            have hsub : T'.filter (fun z ↦ z ≠ w ∧ ¬ G.Adj w z) ⊆
                T.filter (fun z ↦ z ≠ w ∧ ¬ G.Adj w z) := by
              intro z hz
              have ⟨hzT', hzw⟩ := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzT'), hzw⟩
            exact (Finset.card_le_card hsub).trans (hcoT w hwT)
          obtain ⟨ν', hν'_acc, hν'_sup, hν'_cov⟩ :=
            ih (n - 2) (by omega) T' hT'_card (by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩) (by omega) hcoT'
          have hdisj : ∀ x, (mkEdgeCC u v).val x ≠ x → ν'.val x = x := by
            intro x hx
            by_contra hmv
            have hxT' := hν'_sup x hmv
            have hxv := (Finset.mem_erase.mp hxT').1
            have hxu := (Finset.mem_erase.mp (Finset.mem_erase.mp hxT').2).1
            exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxv)
          refine ⟨unionDisjoint ν' (mkEdgeCC u v) hdisj,
            isAcceptable_unionDisjoint hdisj hν'_acc (mkEdgeCC_acc huv), ?_, ?_⟩
          · intro x hx
            by_cases h1 : ν'.val x = x
            · rw [unionDisjoint_apply_of_fixed hdisj h1] at hx
              by_cases hxu : x = u
              · exact hxu ▸ hu
              · by_cases hxv : x = v
                · exact hxv ▸ hv
                · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hν'_sup x h1))
          · intro x hx
            by_cases hxu : x = u
            · subst hxu
              have hfx : ν'.val x = x := by
                by_contra hmv
                exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hν'_sup x hmv)).2).1 rfl
              rw [unionDisjoint_apply_of_fixed hdisj hfx]; simp [mkEdgeCC]; exact huv_ne.symm
            · by_cases hxv : x = v
              · subst hxv
                have hfx : ν'.val x = x := by
                  by_contra hmv
                  exact (Finset.mem_erase.mp (hν'_sup x hmv)).1 rfl
                rw [unionDisjoint_apply_of_fixed hdisj hfx]; simp [mkEdgeCC]; exact huv_ne
              · have hxT' : x ∈ T' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
                rw [unionDisjoint_apply_of_moved hdisj (hν'_cov x hxT')]
                exact hν'_cov x hxT'
  exact haux S.card S rfl heven hne2 hco

omit [Fintype α] in
/-- Every even-size clique admits a perfect matching inside itself. -/
private lemma exists_pm_of_clique [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (heven : 2 ∣ S.card)
    (hcliq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    ∃ ν : Matching α, IsAcceptable G ν ∧
      (∀ x, ν.val x ≠ x → x ∈ S) ∧ (∀ x ∈ S, ν.val x ≠ x) := by
  by_cases h2 : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hadj : G.Adj a b := hcliq a (by simp) b (by simp) hab
    refine ⟨mkEdgeCC a b, mkEdgeCC_acc hadj, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · by_cases hxb : x = b
        · simp [hxb]
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxa hxb) hx
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [mkEdgeCC]; exact hab.symm
      · simp [mkEdgeCC]; exact hab
  · refine exists_pm_of_nonAdj_le_one S heven h2 (fun u hu ↦ ?_)
    have hempty : (S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv hvu hna; exact hna (hcliq u hu v hv hvu.symm)
    rw [hempty]; simp

/-- A good (mutual-top-`k`) matching `μ₀` maximizing `(|matched|, |matched ∩ H|)` lexicographically:
no unmatched pair is mutually top-`k`, and no edge `(w, y)` of `μ₀` with `w ∉ H` can swap `w`
for an unmatched `j ∈ H`. -/
private lemma exists_core_max_good [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (H : Finset α) :
    ∃ μ₀ : Matching α,
      IsAcceptable G μ₀ ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k) ∧
      (∀ u v, μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) ∧
      (∀ w j, w ∉ H → μ₀.val w ≠ w → j ∈ H → μ₀.val j = j → G.Adj (μ₀.val w) j →
        ¬ (p.rank (μ₀.val w) j ≤ k ∧ p.rank j (μ₀.val w) ≤ k)) := by
  classical
  let isGood (μ : Matching α) : Prop :=
    IsAcceptable G μ ∧ ∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k
  let score (μ : Matching α) : ℕ :=
    (Fintype.card α + 1) * (Finset.univ.filter fun x ↦ μ.val x ≠ x).card +
      (H.filter fun x ↦ μ.val x ≠ x).card
  let goods : Finset (Matching α) := Finset.univ.filter isGood
  have hne : goods.Nonempty := ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image goods score hne
  have ⟨hacc₀, hgood₀⟩ := (Finset.mem_filter.mp hμ₀_mem).2
  refine ⟨μ₀, hacc₀, hgood₀, ?_, ?_⟩
  · intro u v hu hv huv ⟨hruv, hrvu⟩
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hdisj : ∀ x, (mkEdgeCC u v).val x ≠ x → μ₀.val x = x := by
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ hu
      · by_cases hxv : x = v
        · exact hxv ▸ hv
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
    let μ' := unionDisjoint μ₀ (mkEdgeCC u v) hdisj
    have hgood' : isGood μ' := by
      refine ⟨isAcceptable_unionDisjoint hdisj hacc₀ (mkEdgeCC_acc huv), fun x hx ↦ ?_⟩
      by_cases hmx : μ₀.val x = x
      · rw [unionDisjoint_apply_of_fixed hdisj hmx] at hx ⊢
        by_cases hxu : x = u
        · subst hxu; simp [mkEdgeCC, hruv]
        · by_cases hxv : x = v
          · subst hxv; simp [mkEdgeCC, hrvu]
          · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
      · rw [unionDisjoint_apply_of_moved hdisj hmx]; exact hgood₀ x hmx
    have hsub_u : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊂
        (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [unionDisjoint_apply_of_fixed hdisj hu]; simp [mkEdgeCC]; exact huv_ne.symm
        · simp [hu]
      · intro x hx
        have hmx : μ₀.val x ≠ x := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [unionDisjoint_apply_of_moved hdisj hmx]; exact hmx⟩
    have hcard_lt := Finset.card_lt_card hsub_u
    have hH_le : (H.filter fun x ↦ μ₀.val x ≠ x).card ≤ Fintype.card α :=
      (Finset.card_le_univ _).trans le_rfl
    have hlt : score μ₀ < score μ' := by
      dsimp only [score]; nlinarith
    exact not_lt.mpr (hμ₀_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)) hlt
  · intro w j hw hmw hj hfj hadj ⟨hryj, hrjy⟩
    set y := μ₀.val w
    have hyw : μ₀.val y = w := μ₀.2 w
    have hjw : j ≠ w := fun h ↦ hw (h ▸ hj)
    have hjy : j ≠ y := fun h ↦ by
      have := h ▸ hfj; rw [hyw] at this; exact hmw this.symm
    have hyj_ne : y ≠ j := hjy.symm
    let μ₁ := delEdgeCC μ₀ w
    have hdisj : ∀ x, (mkEdgeCC y j).val x ≠ x → μ₁.val x = x := by
      intro x hx
      by_cases hxy : x = y
      · subst hxy; exact delEdgeCC_apply_right μ₀ w
      · by_cases hxj : x = j
        · subst hxj; rw [delEdgeCC_apply_other μ₀ hjw hjy]; exact hfj
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxy hxj) hx
    let μ' := unionDisjoint μ₁ (mkEdgeCC y j) hdisj
    have hgood' : isGood μ' := by
      refine ⟨isAcceptable_unionDisjoint hdisj (delEdgeCC_acc hacc₀ w) (mkEdgeCC_acc hadj),
        fun x hx ↦ ?_⟩
      by_cases hxy : x = y
      · rw [hxy, unionDisjoint_apply_of_fixed hdisj (delEdgeCC_apply_right μ₀ w)]
        simpa [mkEdgeCC, y] using hryj
      · by_cases hxj : x = j
        · rw [hxj, unionDisjoint_apply_of_fixed hdisj (by rw [delEdgeCC_apply_other μ₀ hjw hjy]; exact hfj)]
          simpa [mkEdgeCC] using hrjy
        · by_cases hxw : x = w
          · rw [hxw] at hx
            have hfx : μ₁.val w = w := delEdgeCC_apply_left μ₀ w
            rw [unionDisjoint_apply_of_fixed hdisj hfx] at hx
            exact absurd (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hmw h.symm) hjw.symm) hx
          · have hμ₁x : μ₁.val x = μ₀.val x := delEdgeCC_apply_other μ₀ hxw hxy
            by_cases hmx : μ₀.val x = x
            · rw [unionDisjoint_apply_of_fixed hdisj (hμ₁x.trans hmx)] at hx
              exact absurd (Equiv.swap_apply_of_ne_of_ne hxy hxj) hx
            · rw [unionDisjoint_apply_of_moved hdisj (by rw [hμ₁x]; exact hmx), hμ₁x]
              exact hgood₀ x hmx
    have hset_u : (Finset.univ.filter fun x ↦ μ'.val x ≠ x) =
        insert j ((Finset.univ.filter fun x ↦ μ₀.val x ≠ x).erase w) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hxj : x = j
      · rw [hxj]
        have hmv : μ'.val j ≠ j := by
          rw [unionDisjoint_apply_of_fixed hdisj (by rw [delEdgeCC_apply_other μ₀ hjw hjy]; exact hfj)]
          simp [mkEdgeCC]; exact hyj_ne
        simp [hmv]
      · by_cases hxw : x = w
        · rw [hxw]
          have hfx : μ'.val w = w := by
            rw [unionDisjoint_apply_of_fixed hdisj (delEdgeCC_apply_left μ₀ w)]
            exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hmw h.symm) hjw.symm
          simp [hfx, hjw.symm]
        · by_cases hxy : x = y
          · rw [hxy]
            have hmv' : μ'.val y ≠ y := by
              rw [unionDisjoint_apply_of_fixed hdisj (delEdgeCC_apply_right μ₀ w)]
              simp [mkEdgeCC, y]; exact hyj_ne.symm
            have hmv₀ : μ₀.val y ≠ y := by rw [hyw]; exact fun h ↦ hmw h.symm
            simp [hmv', hmv₀, hmw]
          · have hμ₁x : μ₁.val x = μ₀.val x := delEdgeCC_apply_other μ₀ hxw hxy
            have hEq : μ'.val x = μ₀.val x := by
              by_cases hmx : μ₀.val x = x
              · rw [unionDisjoint_apply_of_fixed hdisj (hμ₁x.trans hmx)]
                show (Equiv.swap y j) x = μ₀.val x
                rw [Equiv.swap_apply_of_ne_of_ne hxy hxj, hmx]
              · rw [unionDisjoint_apply_of_moved hdisj (by rw [hμ₁x]; exact hmx), hμ₁x]
            simp [hxj, hxw, hEq]
    have hcard_u : (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card =
        (Finset.univ.filter fun x ↦ μ₀.val x ≠ x).card := by
      have hw_mem : w ∈ Finset.univ.filter (fun x ↦ μ₀.val x ≠ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmw⟩
      rw [hset_u, Finset.card_insert_of_notMem (by simp [hfj]),
        Finset.card_erase_of_mem hw_mem]
      have hpos : 0 < (Finset.univ.filter fun x ↦ μ₀.val x ≠ x).card :=
        Finset.card_pos.mpr ⟨w, hw_mem⟩
      omega
    have hset_H : (H.filter fun x ↦ μ'.val x ≠ x) =
        insert j (H.filter fun x ↦ μ₀.val x ≠ x) := by
      ext x
      have hiff : μ'.val x ≠ x ↔ x = j ∨ x ≠ w ∧ μ₀.val x ≠ x := by
        have := Finset.ext_iff.mp hset_u x
        simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] using this
      simp only [Finset.mem_filter, Finset.mem_insert, hiff]
      constructor
      · rintro ⟨hxH, rfl | ⟨_, hmx⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxH, hmx⟩
      · rintro (rfl | ⟨hxH, hmx⟩)
        · exact ⟨hj, Or.inl rfl⟩
        · exact ⟨hxH, Or.inr ⟨fun h ↦ hw (h ▸ hxH), hmx⟩⟩
    have hcard_H : (H.filter fun x ↦ μ'.val x ≠ x).card =
        (H.filter fun x ↦ μ₀.val x ≠ x).card + 1 := by
      rw [hset_H, Finset.card_insert_of_notMem (by simp [hfj])]
    have hlt : score μ₀ < score μ' := by
      dsimp only [score]; rw [hcard_u, hcard_H]; omega
    exact not_lt.mpr (hμ₀_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)) hlt

/-- **Theorem 33 (core non-adjacency bound, `GraphBound` form).** If `k ≥ 1`, `Δ(G) ≤ 2 * k`,
the degree-`≥ k` core `H = {v | k ≤ G.degree v}` satisfies `|H| ≤ 2 * k`, and every vertex in `H`
has at most one non-neighbor in `H`, then `GraphBound G k`. -/
theorem graphBound_of_core_nonAdj_le_one [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hH_card : (Finset.univ.filter fun v ↦ k ≤ G.degree v).card ≤ 2 * k)
    (hH_co : ∀ u, k ≤ G.degree u →
      ((Finset.univ.filter fun v ↦ k ≤ G.degree v).filter
        fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card ≤ 1) :
    GraphBound G k := by
  intro p
  set H : Finset α := Finset.univ.filter fun v ↦ k ≤ G.degree v
  have hmemH : ∀ v, v ∈ H ↔ k ≤ G.degree v := fun v ↦ by simp [H]
  obtain ⟨μ₀, hacc₀, hgood₀, hmax1, hmax2⟩ := exists_core_max_good p k H
  set S : Finset α := H.filter fun x ↦ μ₀.val x = x
  have hS_sub : S ⊆ H := Finset.filter_subset _ _
  have hS_fix : ∀ x ∈ S, μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hS_co : ∀ T : Finset α, T ⊆ H →
      ∀ u ∈ T, (T.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card ≤ 1 := by
    intro T hTH u hu
    have hsub : T.filter (fun v ↦ v ≠ u ∧ ¬ G.Adj u v) ⊆
        H.filter (fun v ↦ v ≠ u ∧ ¬ G.Adj u v) :=
      Finset.filter_subset_filter _ hTH
    exact (Finset.card_le_card hsub).trans (hH_co u ((hmemH u).mp (hTH hu)))
  -- Helper: stability of `unionDisjoint μ₀ ν` when `ν` is supported in `U = {x | μ₀ x = x}`
  -- and every vertex of `S` has rank `≤ 2 * k`.
  have hstab_S : ∀ (ν : Matching α) (hν_acc : IsAcceptable G ν)
      (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x),
      (∀ x ∈ S, p.rank x ((unionDisjoint μ₀ ν hdisj).val x) ≤ 2 * k) →
      IsKStable G p.rank k (unionDisjoint μ₀ ν hdisj) := by
    intro ν hν_acc hdisj hS_rk
    have hacc : IsAcceptable G (unionDisjoint μ₀ ν hdisj) :=
      isAcceptable_unionDisjoint hdisj hacc₀ hν_acc
    refine ⟨hacc, fun i j ⟨hadj, _, hi, hj⟩ ↦ ?_⟩
    have hfi : μ₀.val i = i := by
      by_contra h
      rw [unionDisjoint_apply_of_moved hdisj h] at hi
      have := hgood₀ i h; have := p.rank_pos i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra h
      rw [unionDisjoint_apply_of_moved hdisj h] at hj
      have := hgood₀ j h; have := p.rank_pos j i hadj.symm; omega
    have hiH : i ∈ H := by
      rw [hmemH]; by_contra hlt; push_neg at hlt
      have := rank_le_of_deg_lt p hacc hlt; have := p.rank_pos i j hadj; omega
    have hjH : j ∈ H := by
      rw [hmemH]; by_contra hlt; push_neg at hlt
      have := rank_le_of_deg_lt p hacc hlt; have := p.rank_pos j i hadj.symm; omega
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiH, hfi⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjH, hfj⟩
    have hri := hS_rk i hiS
    have hrj := hS_rk j hjS
    exact hmax1 i j hfi hfj hadj ⟨by omega, by omega⟩
  -- Helper: if `S` has no internal edges, `μ₀` itself is `k`-stable.
  have hstab_no_edge : (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → IsKStable G p.rank k μ₀ := by
    intro hno
    refine ⟨hacc₀, fun i j ⟨hadj, _, hi, hj⟩ ↦ ?_⟩
    have hfi : μ₀.val i = i := by
      by_contra h; have := hgood₀ i h; have := p.rank_pos i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra h; have := hgood₀ j h; have := p.rank_pos j i hadj.symm; omega
    have hiH : i ∈ H := by
      rw [hmemH]; by_contra hlt; push_neg at hlt
      have := rank_le_of_deg_lt p hacc₀ hlt; have := p.rank_pos i j hadj; omega
    have hjH : j ∈ H := by
      rw [hmemH]; by_contra hlt; push_neg at hlt
      have := rank_le_of_deg_lt p hacc₀ hlt; have := p.rank_pos j i hadj.symm; omega
    exact hno i (Finset.mem_filter.mpr ⟨hiH, hfi⟩) j (Finset.mem_filter.mpr ⟨hjH, hfj⟩) hadj
  by_cases hle1 : S.card ≤ 1
  · refine ⟨μ₀, hstab_no_edge fun a ha b hb hab ↦ ?_⟩
    have hne : a ≠ b := G.ne_of_adj hab
    have h2 : ({a, b} : Finset α) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card h2; rw [Finset.card_pair hne] at this; omega
  · by_cases heven : 2 ∣ S.card
    · by_cases h2 : S.card = 2
      · obtain ⟨a, b, hab_ne, hSab⟩ := Finset.card_eq_two.mp h2
        by_cases hadj : G.Adj a b
        · have hdisj : ∀ x, (mkEdgeCC a b).val x ≠ x → μ₀.val x = x := by
            intro x hx
            by_cases hxa : x = a
            · exact hS_fix x (by rw [hxa, hSab]; simp)
            · by_cases hxb : x = b
              · exact hS_fix x (by rw [hxb, hSab]; simp)
              · exact absurd (Equiv.swap_apply_of_ne_of_ne hxa hxb) hx
          refine ⟨unionDisjoint μ₀ (mkEdgeCC a b) hdisj,
            hstab_S (mkEdgeCC a b) (mkEdgeCC_acc hadj) hdisj fun x hx ↦ ?_⟩
          have hxab : x = a ∨ x = b := by rw [hSab] at hx; simpa using hx
          have hfx : μ₀.val x = x := (Finset.mem_filter.mp hx).2
          rw [unionDisjoint_apply_of_fixed hdisj hfx]
          rcases hxab with rfl | rfl
          · simp only [mkEdgeCC, Equiv.swap_apply_left]; exact (p.rank_le _ _ hadj).trans (hdeg _)
          · simp only [mkEdgeCC, Equiv.swap_apply_right]
            exact (p.rank_le _ _ hadj.symm).trans (hdeg _)
        · refine ⟨μ₀, hstab_no_edge fun u hu v hv huv ↦ ?_⟩
          rw [hSab] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.loopless _ huv
          · exact hadj huv
          · exact hadj huv.symm
          · exact G.loopless _ huv
      · obtain ⟨ν, hν_acc, hν_sup, hν_cov⟩ :=
          exists_pm_of_nonAdj_le_one S heven h2 (hS_co S hS_sub)
        have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
          (Finset.mem_filter.mp (hν_sup x hx)).2
        refine ⟨unionDisjoint μ₀ ν hdisj, hstab_S ν hν_acc hdisj fun x hx ↦ ?_⟩
        rw [unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hx).2]
        exact (p.rank_le x (ν.val x) ((hν_acc x).resolve_left (hν_cov x hx))).trans (hdeg x)
    · -- `S.card` is odd and `≥ 3`
      have hge3 : 3 ≤ S.card := by omega
      by_cases h3non : S.card = 3 ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b
      · obtain ⟨hS3, a, haS, b, hbS, hab_ne, hnab⟩ := h3non
        have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS⟩
        have hrem_card : ((S.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haS]; omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem_card
        have hc_mem : c ∈ (S.erase a).erase b := by rw [hc_eq]; simp
        have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
        have hS_elt : ∀ x ∈ S, x = a ∨ x = b ∨ x = c := by
          intro x hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · have hx' : x ∈ (S.erase a).erase b :=
                Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
              rw [hc_eq] at hx'; exact Or.inr (Or.inr (Finset.mem_singleton.mp hx'))
        have hca_adj : G.Adj c a := by
          by_contra hnca
          have h2 : ({b, c} : Finset α) ⊆ S.filter fun v ↦ v ≠ a ∧ ¬ G.Adj a v := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hbS, hab_ne.symm, hnab⟩
            · exact Finset.mem_filter.mpr ⟨hcS, hca, fun h ↦ hnca h.symm⟩
          have := Finset.card_le_card h2; rw [Finset.card_pair hcb.symm] at this
          have := hS_co S hS_sub a haS; omega
        have hcb_adj : G.Adj c b := by
          by_contra hncb
          have h2 : ({a, c} : Finset α) ⊆ S.filter fun v ↦ v ≠ b ∧ ¬ G.Adj b v := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨haS, hab_ne, fun h ↦ hnab h.symm⟩
            · exact Finset.mem_filter.mpr ⟨hcS, hcb, fun h ↦ hncb h.symm⟩
          have := Finset.card_le_card h2; rw [Finset.card_pair hca.symm] at this
          have := hS_co S hS_sub b hbS; omega
        -- Match `c` to whichever of `a, b` it ranks better.
        have hmatch_best : ∀ (x y : α), x ∈ S → y ∈ S → G.Adj c x → ¬ G.Adj x y →
            (∀ z ∈ S, z = x ∨ z = y ∨ z = c) → p.rank c x ≤ p.rank c y →
            ∃ μ : Matching α, IsKStable G p.rank k μ := by
          intro x y hxS _ hcx hxy_nadj hSxy hbest
          have hdisj : ∀ z, (mkEdgeCC c x).val z ≠ z → μ₀.val z = z := by
            intro z hz
            by_cases hzc : z = c
            · exact hS_fix z (hzc ▸ hcS)
            · by_cases hzx : z = x
              · exact hS_fix z (hzx ▸ hxS)
              · exact absurd (Equiv.swap_apply_of_ne_of_ne hzc hzx) hz
          let μ := unionDisjoint μ₀ (mkEdgeCC c x) hdisj
          have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hacc₀ (mkEdgeCC_acc hcx)
          refine ⟨μ, hacc, fun i j ⟨hadj, hne, hi, hj⟩ ↦ ?_⟩
          have hfi : μ₀.val i = i := by
            by_contra h; rw [unionDisjoint_apply_of_moved hdisj h] at hi
            have := hgood₀ i h; have := p.rank_pos i j hadj; omega
          have hfj : μ₀.val j = j := by
            by_contra h; rw [unionDisjoint_apply_of_moved hdisj h] at hj
            have := hgood₀ j h; have := p.rank_pos j i hadj.symm; omega
          have hiH : i ∈ H := by
            rw [hmemH]; by_contra hlt; push_neg at hlt
            have := rank_le_of_deg_lt p hacc hlt; have := p.rank_pos i j hadj; omega
          have hjH : j ∈ H := by
            rw [hmemH]; by_contra hlt; push_neg at hlt
            have := rank_le_of_deg_lt p hacc hlt; have := p.rank_pos j i hadj.symm; omega
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiH, hfi⟩
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjH, hfj⟩
          have hμc : μ.val c = x := by
            rw [unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hcS).2]
            simp [mkEdgeCC]
          have hμx : μ.val x = c := by
            rw [unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hxS).2]
            simp [mkEdgeCC]
          rcases hSxy i hiS with rfl | rfl | rfl <;> rcases hSxy j hjS with rfl | rfl | rfl
          · exact G.loopless _ hadj
          · exact hxy_nadj hadj
          · exact hne hμx
          · exact hxy_nadj hadj.symm
          · exact G.loopless _ hadj
          · rw [hμc] at hj; omega
          · exact hne hμc
          · rw [hμc] at hi; omega
          · exact G.loopless _ hadj
        by_cases hcmp : p.rank c a ≤ p.rank c b
        · exact hmatch_best a b haS hbS hca_adj hnab hS_elt hcmp
        · exact hmatch_best b a hbS haS hcb_adj (fun h ↦ hnab h.symm)
            (fun z hz ↦ by rcases hS_elt z hz with rfl | rfl | rfl <;> simp) (by omega)
      · -- Either `S.card ≥ 5` (odd) or `S.card = 3` and `S` is a clique:
        -- deleting any vertex `u₀ ∈ S` yields an even set admitting a perfect matching.
        have hpm_erase : ∀ u₀ ∈ S, ∃ ν' : Matching α, IsAcceptable G ν' ∧
            (∀ x, ν'.val x ≠ x → x ∈ S.erase u₀) ∧ (∀ x ∈ S.erase u₀, ν'.val x ≠ x) := by
          intro u₀ hu₀
          have hev' : 2 ∣ (S.erase u₀).card := by
            rw [Finset.card_erase_of_mem hu₀]; omega
          by_cases h3 : S.card = 3
          · have hcliq : ∀ x ∈ S.erase u₀, ∀ y ∈ S.erase u₀, x ≠ y → G.Adj x y := by
              intro x hx y hy hxy
              by_contra hna
              exact h3non ⟨h3, x, Finset.mem_of_mem_erase hx, y, Finset.mem_of_mem_erase hy, hxy, hna⟩
            exact exists_pm_of_clique (S.erase u₀) hev' hcliq
          · have hne2 : (S.erase u₀).card ≠ 2 := by
              rw [Finset.card_erase_of_mem hu₀]; omega
            exact exists_pm_of_nonAdj_le_one (S.erase u₀) hev' hne2
              (hS_co _ ((Finset.erase_subset u₀ S).trans hS_sub))
        by_cases hlt2k : ∃ u₀ ∈ S, G.degree u₀ < 2 * k
        · obtain ⟨u₀, hu₀, hdu₀⟩ := hlt2k
          obtain ⟨ν', hν'_acc, hν'_sup, hν'_cov⟩ := hpm_erase u₀ hu₀
          have hdisj : ∀ x, ν'.val x ≠ x → μ₀.val x = x := fun x hx ↦
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hν'_sup x hx))).2
          refine ⟨unionDisjoint μ₀ ν' hdisj, hstab_S ν' hν'_acc hdisj fun x hx ↦ ?_⟩
          rw [unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hx).2]
          by_cases hxu : x = u₀
          · subst hxu
            have hfx : ν'.val x = x := by
              by_contra hmv; exact (Finset.mem_erase.mp (hν'_sup x hmv)).1 rfl
            rw [hfx, p.rank_self]; omega
          · have hx' : x ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hxu, hx⟩
            exact (p.rank_le x (ν'.val x) ((hν'_acc x).resolve_left (hν'_cov x hx'))).trans (hdeg x)
        · push_neg at hlt2k
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hdu₀ : G.degree u₀ = 2 * k := le_antisymm (hdeg u₀) (hlt2k u₀ hu₀)
          -- Since `|H| ≤ 2 * k` and `u₀ ∈ H`, `u₀` has a neighbor `w ∉ H`.
          have hw_ex : ∃ w, G.Adj u₀ w ∧ w ∉ H := by
            have hlt_card : (H.erase u₀).card < (G.neighborFinset u₀).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hdu₀,
                Finset.card_erase_of_mem (hS_sub hu₀)]
              have hHpos : 0 < H.card := Finset.card_pos.mpr ⟨u₀, hS_sub hu₀⟩
              omega
            obtain ⟨w, hwN, hwH⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
            have hadj : G.Adj u₀ w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            have hwu : w ≠ u₀ := (G.ne_of_adj hadj).symm
            exact ⟨w, hadj, fun hw ↦ hwH (Finset.mem_erase.mpr ⟨hwu, hw⟩)⟩
          obtain ⟨w, huw, hwH⟩ := hw_ex
          have hdw : G.degree w < k := by rw [hmemH] at hwH; omega
          by_cases hfw : μ₀.val w = w
          · obtain ⟨ν', hν'_acc, hν'_sup, hν'_cov⟩ := hpm_erase u₀ hu₀
            have hdisj_ν : ∀ x, (mkEdgeCC u₀ w).val x ≠ x → ν'.val x = x := by
              intro x hx
              by_contra hmv
              have hx' := hν'_sup x hmv
              have hxu : x ≠ u₀ := (Finset.mem_erase.mp hx').1
              have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub (Finset.mem_of_mem_erase hx'))
              exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxw)
            let ν := unionDisjoint ν' (mkEdgeCC u₀ w) hdisj_ν
            have hν_acc : IsAcceptable G ν :=
              isAcceptable_unionDisjoint hdisj_ν hν'_acc (mkEdgeCC_acc huw)
            have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
              intro x hx
              by_cases h1 : ν'.val x = x
              · rw [unionDisjoint_apply_of_fixed hdisj_ν h1] at hx
                by_cases hxu : x = u₀
                · exact hS_fix x (hxu ▸ hu₀)
                · by_cases hxw : x = w
                  · exact hxw ▸ hfw
                  · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxw) hx
              · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hν'_sup x h1))).2
            refine ⟨unionDisjoint μ₀ ν hdisj, hstab_S ν hν_acc hdisj fun x hx ↦ ?_⟩
            rw [unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hx).2]
            by_cases hxu : x = u₀
            · subst hxu
              have hfx : ν'.val x = x := by
                by_contra hmv; exact (Finset.mem_erase.mp (hν'_sup x hmv)).1 rfl
              rw [unionDisjoint_apply_of_fixed hdisj_ν hfx]
              simp only [mkEdgeCC, Equiv.swap_apply_left]
              exact (p.rank_le x w huw).trans (hdeg x)
            · have hx' : x ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hxu, hx⟩
              rw [unionDisjoint_apply_of_moved hdisj_ν (hν'_cov x hx')]
              exact (p.rank_le x (ν'.val x) ((hν'_acc x).resolve_left (hν'_cov x hx'))).trans (hdeg x)
          · set y := μ₀.val w
            have hyw : μ₀.val y = w := μ₀.2 w
            let μ₁ := delEdgeCC μ₀ w
            have hacc₁ : IsAcceptable G μ₁ := delEdgeCC_acc hacc₀ w
            by_cases hyH : y ∈ H
            · -- `y ∈ H` and `y ∉ S`: delete `(w, y)` from `μ₀` and match all of `insert y S`.
              have hyS : y ∉ S := fun h ↦ by
                have := (Finset.mem_filter.mp h).2; rw [hyw] at this; exact hfw this.symm
              let T := insert y S
              have hT_sub : T ⊆ H := Finset.insert_subset_iff.mpr ⟨hyH, hS_sub⟩
              have hT_card : T.card = S.card + 1 := Finset.card_insert_of_notMem hyS
              have hT_ev : 2 ∣ T.card := by omega
              have hT_ne2 : T.card ≠ 2 := by omega
              obtain ⟨ν, hν_acc, hν_sup, hν_cov⟩ :=
                exists_pm_of_nonAdj_le_one T hT_ev hT_ne2 (hS_co T hT_sub)
              have hdisj : ∀ x, ν.val x ≠ x → μ₁.val x = x := by
                intro x hx
                have hxT := hν_sup x hx
                rcases Finset.mem_insert.mp hxT with rfl | hxS
                · exact delEdgeCC_apply_right μ₀ w
                · have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub hxS)
                  have hxy : x ≠ y := fun h ↦ hyS (h ▸ hxS)
                  rw [delEdgeCC_apply_other μ₀ hxw hxy]
                  exact (Finset.mem_filter.mp hxS).2
              let μ := unionDisjoint μ₁ ν hdisj
              have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hacc₁ hν_acc
              refine ⟨μ, hacc, fun i j ⟨hadj, _, hi, hj⟩ ↦ ?_⟩
              have hmemT : ∀ z, (∀ r, p.rank z r + k ≤ p.rank z (μ.val z) → 1 ≤ p.rank z r → False) ∨
                  z ∈ T := by
                intro z
                by_cases hzT : z ∈ T
                · exact Or.inr hzT
                · left; intro r hr hpos
                  by_cases hzH : z ∈ H
                  · have hzw : z ≠ w := fun h ↦ hwH (h ▸ hzH)
                    have hzy : z ≠ y := fun h ↦ hzT (Finset.mem_insert.mpr (Or.inl h))
                    have hmz : μ₀.val z ≠ z := fun h ↦
                      hzT (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hzH, h⟩)))
                    have hμ₁z : μ₁.val z = μ₀.val z := delEdgeCC_apply_other μ₀ hzw hzy
                    rw [unionDisjoint_apply_of_moved hdisj (by rw [hμ₁z]; exact hmz), hμ₁z] at hr
                    have := hgood₀ z hmz; omega
                  · rw [hmemH] at hzH; push_neg at hzH
                    have := rank_le_of_deg_lt p hacc hzH; omega
              have hiT : i ∈ T := (hmemT i).resolve_left fun h ↦ h j hi (p.rank_pos i j hadj)
              have hjT : j ∈ T := (hmemT j).resolve_left fun h ↦ h i hj (p.rank_pos j i hadj.symm)
              have hri : p.rank i (μ.val i) ≤ 2 * k := by
                have hmv := hν_cov i hiT
                rw [unionDisjoint_apply_of_fixed hdisj (hdisj i hmv)]
                exact (p.rank_le i (ν.val i) ((hν_acc i).resolve_left hmv)).trans (hdeg i)
              have hrj : p.rank j (μ.val j) ≤ 2 * k := by
                have hmv := hν_cov j hjT
                rw [unionDisjoint_apply_of_fixed hdisj (hdisj j hmv)]
                exact (p.rank_le j (ν.val j) ((hν_acc j).resolve_left hmv)).trans (hdeg j)
              have hrij : p.rank i j ≤ k := by omega
              have hrji : p.rank j i ≤ k := by omega
              rcases Finset.mem_insert.mp hiT with rfl | hiS <;>
                rcases Finset.mem_insert.mp hjT with rfl | hjS
              · exact G.loopless _ hadj
              · exact hmax2 w j hwH hfw (hS_sub hjS) (Finset.mem_filter.mp hjS).2 hadj ⟨hrij, hrji⟩
              · exact hmax2 w i hwH hfw (hS_sub hiS) (Finset.mem_filter.mp hiS).2 hadj.symm ⟨hrji, hrij⟩
              · exact hmax1 i j (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hjS).2
                  hadj ⟨hrij, hrji⟩
            · -- `y ∉ H`: delete `(w, y)` from `μ₀`, match `(u₀, w)`, and match `S.erase u₀`.
              have hdy : G.degree y < k := by rw [hmemH] at hyH; omega
              obtain ⟨ν', hν'_acc, hν'_sup, hν'_cov⟩ := hpm_erase u₀ hu₀
              have hdisj_ν : ∀ x, (mkEdgeCC u₀ w).val x ≠ x → ν'.val x = x := by
                intro x hx
                by_contra hmv
                have hx' := hν'_sup x hmv
                have hxu : x ≠ u₀ := (Finset.mem_erase.mp hx').1
                have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub (Finset.mem_of_mem_erase hx'))
                exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxw)
              let ν := unionDisjoint ν' (mkEdgeCC u₀ w) hdisj_ν
              have hν_acc : IsAcceptable G ν :=
                isAcceptable_unionDisjoint hdisj_ν hν'_acc (mkEdgeCC_acc huw)
              have hdisj : ∀ x, ν.val x ≠ x → μ₁.val x = x := by
                intro x hx
                by_cases h1 : ν'.val x = x
                · rw [unionDisjoint_apply_of_fixed hdisj_ν h1] at hx
                  by_cases hxu : x = u₀
                  · subst hxu
                    have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub hu₀)
                    have hxy : x ≠ y := fun h ↦ hyH (h ▸ hS_sub hu₀)
                    rw [delEdgeCC_apply_other μ₀ hxw hxy]
                    exact (Finset.mem_filter.mp hu₀).2
                  · by_cases hxw : x = w
                    · subst hxw; exact delEdgeCC_apply_left μ₀ x
                    · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxw) hx
                · have hxS : x ∈ S := Finset.mem_of_mem_erase (hν'_sup x h1)
                  have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub hxS)
                  have hxy : x ≠ y := fun h ↦ hyH (h ▸ hS_sub hxS)
                  rw [delEdgeCC_apply_other μ₀ hxw hxy]
                  exact (Finset.mem_filter.mp hxS).2
              let μ := unionDisjoint μ₁ ν hdisj
              have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hacc₁ hν_acc
              refine ⟨μ, hacc, fun i j ⟨hadj, _, hi, hj⟩ ↦ ?_⟩
              have hmemS : ∀ z, (∀ r, p.rank z r + k ≤ p.rank z (μ.val z) → 1 ≤ p.rank z r → False) ∨
                  z ∈ S := by
                intro z
                by_cases hzS : z ∈ S
                · exact Or.inr hzS
                · left; intro r hr hpos
                  by_cases hzH : z ∈ H
                  · have hzw : z ≠ w := fun h ↦ hwH (h ▸ hzH)
                    have hzy : z ≠ y := fun h ↦ hyH (h ▸ hzH)
                    have hmz : μ₀.val z ≠ z := fun h ↦
                      hzS (Finset.mem_filter.mpr ⟨hzH, h⟩)
                    have hμ₁z : μ₁.val z = μ₀.val z := delEdgeCC_apply_other μ₀ hzw hzy
                    rw [unionDisjoint_apply_of_moved hdisj (by rw [hμ₁z]; exact hmz), hμ₁z] at hr
                    have := hgood₀ z hmz; omega
                  · rw [hmemH] at hzH; push_neg at hzH
                    have := rank_le_of_deg_lt p hacc hzH; omega
              have hiS : i ∈ S := (hmemS i).resolve_left fun h ↦ h j hi (p.rank_pos i j hadj)
              have hjS : j ∈ S := (hmemS j).resolve_left fun h ↦ h i hj (p.rank_pos j i hadj.symm)
              have hrk_S : ∀ x ∈ S, p.rank x (μ.val x) ≤ 2 * k := by
                intro x hxS
                have hxw : x ≠ w := fun h ↦ hwH (h ▸ hS_sub hxS)
                have hxy : x ≠ y := fun h ↦ hyH (h ▸ hS_sub hxS)
                have hμ₁x : μ₁.val x = x := by
                  rw [delEdgeCC_apply_other μ₀ hxw hxy]; exact (Finset.mem_filter.mp hxS).2
                rw [unionDisjoint_apply_of_fixed hdisj hμ₁x]
                by_cases hxu : x = u₀
                · subst hxu
                  have hfx : ν'.val x = x := by
                    by_contra hmv; exact (Finset.mem_erase.mp (hν'_sup x hmv)).1 rfl
                  rw [unionDisjoint_apply_of_fixed hdisj_ν hfx]
                  simp only [mkEdgeCC, Equiv.swap_apply_left]
                  exact (p.rank_le x w huw).trans (hdeg x)
                · have hx' : x ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hxu, hxS⟩
                  rw [unionDisjoint_apply_of_moved hdisj_ν (hν'_cov x hx')]
                  exact (p.rank_le x (ν'.val x) ((hν'_acc x).resolve_left (hν'_cov x hx'))).trans (hdeg x)
              have hri := hrk_S i hiS
              have hrj := hrk_S j hjS
              exact hmax1 i j (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hjS).2
                hadj ⟨by omega, by omega⟩

/-- **Theorem 33 (core non-adjacency bound).** If `k ≥ 1`, `Δ(G) ≤ 2 * k`,
the degree-`≥ k` core `H = {v | k ≤ G.degree v}` has `|H| ≤ 2 * k`, and every vertex in `H`
has at most one non-neighbor in `H`, then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_core_nonAdj_le_one [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hH_card : (Finset.univ.filter fun v ↦ k ≤ G.degree v).card ≤ 2 * k)
    (hH_co : ∀ u, k ≤ G.degree u →
      ((Finset.univ.filter fun v ↦ k ≤ G.degree v).filter
        fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card ≤ 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_core_nonAdj_le_one hk hdeg hH_card hH_co)

/-- **Theorem 33a (core-clique bound).** If `k ≥ 1`, `Δ(G) ≤ 2 * k`, and the degree-`≥ k` core
`H = {v | k ≤ G.degree v}` is a clique of size at most `2 * k`, then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_core_clique [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hH_card : (Finset.univ.filter fun v ↦ k ≤ G.degree v).card ≤ 2 * k)
    (hH_clique : ∀ u v, k ≤ G.degree u → k ≤ G.degree v → u ≠ v → G.Adj u v) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_core_nonAdj_le_one hk hdeg hH_card (fun u hu ↦ ?_)
  have hempty : ((Finset.univ.filter fun v ↦ k ≤ G.degree v).filter
      fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hv hvu hna; exact hna (hH_clique u v hu hv hvu.symm)
  rw [hempty]; simp

/-- **Theorem 33b (unconditional `k ≥ 3` core-clique bound).** For `k ≥ 3` and `Δ(G) ≤ 2 * k`,
if the degree-`≥ k` core `{v | k ≤ G.degree v}` is a clique (of any size), then
`graphThreshold G ≤ k`. Sharp at `k = 1` (`K_3`) and `k = 2` (`K_5`). -/
theorem graphThreshold_le_of_core_clique_of_three_le [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hH_clique : ∀ u v, k ≤ G.degree u → k ≤ G.degree v → u ≠ v → G.Adj u v) :
    graphThreshold G ≤ k := by
  classical
  set H : Finset α := Finset.univ.filter fun v ↦ k ≤ G.degree v
  by_cases hle : H.card ≤ 2 * k
  · exact graphThreshold_le_of_core_clique (by omega) hdeg hle hH_clique
  · -- `|H| ≥ 2 * k + 1`: since `H` is a clique and `Δ(G) ≤ 2 * k`, `|H| = 2 * k + 1` and
    -- no edge connects `H` to `Hᶜ`.
    have hge : 2 * k + 1 ≤ H.card := by omega
    have hH_sub_nbr : ∀ u ∈ H, H.erase u ⊆ G.neighborFinset u := by
      intro u hu v hv
      have ⟨hvu, hvH⟩ := Finset.mem_erase.mp hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hH_clique u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hvH).2 hvu.symm)
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hcard_H : H.card = 2 * k + 1 := by
      have h1 := Finset.card_le_card (hH_sub_nbr u₀ hu₀)
      rw [Finset.card_erase_of_mem hu₀, SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg u₀; omega
    have hH_closed : ∀ u ∈ H, ∀ w, G.Adj u w → w ∈ H := by
      intro u hu w huw
      have hsub := hH_sub_nbr u hu
      have hle_c : (G.neighborFinset u).card ≤ (H.erase u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, hcard_H]
        have := hdeg u; omega
      have heq := Finset.eq_of_subset_of_card_le hsub hle_c
      have hw_er : w ∈ H.erase u := by
        rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
      exact Finset.mem_of_mem_erase hw_er
    -- Induce `G` on `H` and on `Hᶜ`, then combine via `GraphBound.disjointUnion`.
    let G_H : SimpleGraph {v : α // v ∈ H} := G.induce {v | v ∈ H}
    let G_L : SimpleGraph {v : α // v ∉ H} := G.induce {v | v ∉ H}
    have hbound_H : GraphBound G_H k := by
      have hcard_sub : Fintype.card {v : α // v ∈ H} = 2 * k + 1 := by
        rw [Fintype.card_coe, hcard_H]
      let e : {v : α // v ∈ H} ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hcard_sub
      have htop : GraphBound (⊤ : SimpleGraph (Fin (2 * k + 1))) k := by
        have h7 := graphBound_top (n := 2 * k + 1) (by omega)
        have hk_eq : (2 * k + 1 - 1) / 2 = k := by omega
        rwa [hk_eq] at h7
      exact GraphBound.of_injective e e.injective
        (fun a b hab ↦ (SimpleGraph.top_adj _ _).2 (e.injective.ne (G_H.ne_of_adj hab))) htop
    have hbound_L : GraphBound G_L k := by
      intro pL
      refine ⟨emptyMatching _, isAcceptable_emptyMatching G_L, fun i j ⟨hadj, _, hi, _⟩ ↦ ?_⟩
      have hdeg_le : G_L.degree i ≤ G.degree i.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        exact (SimpleGraph.mem_neighborFinset G i.1 x.1).mpr ((SimpleGraph.mem_neighborFinset G_L i x).mp hx)
      have hlt : G.degree i.1 < k := by
        have hi_not : i.1 ∉ H := i.2
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_not
        exact hi_not
      have hself : pL.rank i ((emptyMatching _).val i) = G_L.degree i + 1 := pL.rank_self i
      have hpos : 1 ≤ pL.rank i j := pL.rank_pos i j hadj
      omega
    have hbound_sum : GraphBound (Roommates.disjointUnion G_H G_L) k :=
      hbound_H.disjointUnion hbound_L
    let f : α → {v : α // v ∈ H} ⊕ {v : α // v ∉ H} :=
      fun v ↦ if hv : v ∈ H then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [f, ha, hb] at hab
      · exact hab
      · exact hab
    have hf_adj : ∀ a b, G.Adj a b → (Roommates.disjointUnion G_H G_L).Adj (f a) (f b) := by
      intro a b hab
      dsimp only [f]
      by_cases ha : a ∈ H
      · have hb : b ∈ H := hH_closed a ha b hab
        rw [dif_pos ha, dif_pos hb]
        exact hab
      · have hb : b ∉ H := fun hb' ↦ ha (hH_closed b hb' a hab.symm)
        rw [dif_neg ha, dif_neg hb]
        exact hab
    exact graphThreshold_le (by omega) (GraphBound.of_injective f hf_inj hf_adj hbound_sum)

/-- **Theorem 33c (split graph with low-degree independent set).** For `k ≥ 1`, if `Δ(G) ≤ 2 * k`
and `G` is a split graph `V = C ⊔ I` (`C` a clique of size `≤ 2 * k`, `I = Cᶜ` an independent set)
whose independent-set vertices all have degree `< k`, then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_split_small_indep_deg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (C : Finset α) (hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (_hI_indep : ∀ u ∉ C, ∀ v ∉ C, ¬ G.Adj u v)
    (hC_card : C.card ≤ 2 * k) (hI_deg : ∀ v ∉ C, G.degree v < k) :
    graphThreshold G ≤ k := by
  have hsub : (Finset.univ.filter fun v ↦ k ≤ G.degree v) ⊆ C := by
    intro v hv
    by_contra hvC
    have := hI_deg v hvC
    have := (Finset.mem_filter.mp hv).2
    omega
  refine graphThreshold_le_of_core_clique hk hdeg
    ((Finset.card_le_card hsub).trans hC_card) (fun u v hu hv huv ↦ ?_)
  exact hC_clique u (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
    v (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)) huv

/-- **Theorem 33d (split graph with clique size `≤ k + 1`).** For `k ≥ 2`, if `Δ(G) ≤ 2 * k`
and `G` is a split graph `V = C ⊔ I` (`C` a clique with `|C| ≤ k + 1`, `I = Cᶜ` an independent
set, with no degree bound on `I` and arbitrary order `|V|`), then `graphThreshold G ≤ k`.
Sharp on `k ≥ 2` at `k = 1` (`K_3`, `|C| = 2`) and on `|C| ≤ k + 1` at `k = 2` (`K_5`, `|C| = 4`). -/
theorem graphThreshold_le_of_split_clique_le_add_one [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (C : Finset α) (hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hI_indep : ∀ u ∉ C, ∀ v ∉ C, ¬ G.Adj u v)
    (hC_card : C.card ≤ k + 1) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le (by omega) fun p ↦ ?_
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  -- Every vertex outside `C` has neighbors only in `C`, so `G.degree w ≤ |C| ≤ k + 1 < 2 * k`.
  have hI_deg : ∀ w ∉ C, G.degree w < 2 * k := by
    intro w hw
    have hsub : G.neighborFinset w ⊆ C := by
      intro x hx
      by_contra hxC
      exact hI_indep w hw x hxC ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  set S : Finset α := C.filter fun x ↦ μ₀.val x = x
  have hS_sub : S ⊆ C := Finset.filter_subset _ _
  have hS_fix : ∀ x ∈ S, μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hS_cliq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v :=
    fun u hu v hv huv ↦ hC_clique u (hS_sub hu) v (hS_sub hv) huv
  by_cases heven : 2 ∣ S.card
  · obtain ⟨ν, hν_acc, hν_sup, hν_cov⟩ := exists_pm_of_clique S heven hS_cliq
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
      (Finset.mem_filter.mp (hν_sup x hx)).2
    refine ⟨unionDisjoint μ₀ ν hdisj,
      isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hdisj fun u hfu hνu hdu _ _ _ ↦ ?_⟩
    have huC : u ∈ C := by
      by_contra hu; have := hI_deg u hu; omega
    exact hν_cov u (Finset.mem_filter.mpr ⟨huC, hfu⟩) hνu
  · by_cases hall : ∀ u ∈ S, G.degree u < 2 * k
    · have hdisj : ∀ x, (emptyMatching α).val x ≠ x → μ₀.val x = x := fun _ h ↦ absurd rfl h
      refine ⟨unionDisjoint μ₀ (emptyMatching α) hdisj,
        isKStable_union_of_covers_highDeg p hdeg hmax (isAcceptable_emptyMatching G) hdisj
          fun u hfu _ hdu _ _ _ ↦ ?_⟩
      have huC : u ∈ C := by
        by_contra hu; have := hI_deg u hu; omega
      have := hall u (Finset.mem_filter.mpr ⟨huC, hfu⟩); omega
    · push_neg at hall
      obtain ⟨u₀, hu₀, hdu₀_ge⟩ := hall
      have hdu₀ : G.degree u₀ = 2 * k := le_antisymm (hdeg u₀) hdu₀_ge
      by_cases hexI : ∃ w ∉ C, G.Adj u₀ w ∧ μ₀.val w = w
      · obtain ⟨w, hwC, huw, hfw⟩ := hexI
        have hev' : 2 ∣ (S.erase u₀).card := by
          rw [Finset.card_erase_of_mem hu₀]; omega
        have hcliq' : ∀ u ∈ S.erase u₀, ∀ v ∈ S.erase u₀, u ≠ v → G.Adj u v :=
          fun u hu v hv huv ↦ hS_cliq u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
        obtain ⟨ν', hν'_acc, hν'_sup, hν'_cov⟩ := exists_pm_of_clique (S.erase u₀) hev' hcliq'
        have hdisj_ν : ∀ x, (mkEdgeCC u₀ w).val x ≠ x → ν'.val x = x := by
          intro x hx
          by_contra hmv
          have hx' := hν'_sup x hmv
          have hxu : x ≠ u₀ := (Finset.mem_erase.mp hx').1
          have hxw : x ≠ w := fun h ↦ hwC (h ▸ hS_sub (Finset.mem_of_mem_erase hx'))
          exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxw)
        let ν := unionDisjoint ν' (mkEdgeCC u₀ w) hdisj_ν
        have hν_acc : IsAcceptable G ν :=
          isAcceptable_unionDisjoint hdisj_ν hν'_acc (mkEdgeCC_acc huw)
        have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
          intro x hx
          by_cases h1 : ν'.val x = x
          · rw [unionDisjoint_apply_of_fixed hdisj_ν h1] at hx
            by_cases hxu : x = u₀
            · exact hS_fix x (hxu ▸ hu₀)
            · by_cases hxw : x = w
              · exact hxw ▸ hfw
              · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxw) hx
          · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hν'_sup x h1))).2
        refine ⟨unionDisjoint μ₀ ν hdisj,
          isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hdisj fun u hfu hνu hdu _ _ _ ↦ ?_⟩
        have huC : u ∈ C := by
          by_contra hu; have := hI_deg u hu; omega
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨huC, hfu⟩
        by_cases hu_eq : u = u₀
        · subst hu_eq
          have hfx : ν'.val u = u := by
            by_contra hmv; exact (Finset.mem_erase.mp (hν'_sup u hmv)).1 rfl
          rw [unionDisjoint_apply_of_fixed hdisj_ν hfx] at hνu
          simp only [mkEdgeCC, Equiv.swap_apply_left] at hνu
          exact (G.ne_of_adj huw).symm hνu
        · have hu' : u ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hu_eq, huS⟩
          rw [unionDisjoint_apply_of_moved hdisj_ν (hν'_cov u hu')] at hνu
          exact hν'_cov u hu' hνu
      · -- Every neighbor `w ∉ C` of `u₀` is `μ₀`-matched into `C \ S`, forcing `S = {u₀}` and
        -- `u₀` has no `μ₀`-unmatched neighbors at all.
        push_neg at hexI
        have hpart := Finset.filter_card_add_filter_neg_card_eq_card
          (s := G.neighborFinset u₀) (p := fun x ↦ x ∈ C)
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdu₀] at hpart
        have hNC_le : ((G.neighborFinset u₀).filter fun x ↦ x ∈ C).card ≤ C.card - 1 := by
          have hsub : (G.neighborFinset u₀).filter (fun x ↦ x ∈ C) ⊆ C.erase u₀ := by
            intro x hx
            have ⟨hxN, hxC⟩ := Finset.mem_filter.mp hx
            have hadj : G.Adj u₀ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hxN
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hxC⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem (hS_sub hu₀)] at this
        have hNI_le : ((G.neighborFinset u₀).filter fun x ↦ x ∉ C).card ≤ C.card - S.card := by
          have hcard_sdiff : (C \ S).card = C.card - S.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
          rw [← hcard_sdiff]
          refine Finset.card_le_card_of_injOn μ₀.val (fun w hw ↦ ?_)
            (fun a _ b _ h ↦ μ₀.val.injective h)
          have ⟨hwN, hwC⟩ := Finset.mem_filter.mp hw
          have huw : G.Adj u₀ w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
          have hmw : μ₀.val w ≠ w := hexI w hwC huw
          have hadj_mw : G.Adj w (μ₀.val w) := (hmax.1 w).resolve_left hmw
          have hmw_C : μ₀.val w ∈ C := by
            by_contra hnotC; exact hI_indep w hwC (μ₀.val w) hnotC hadj_mw
          have hmw_notS : μ₀.val w ∉ S := by
            intro hmem
            have hfx := (Finset.mem_filter.mp hmem).2
            rw [μ₀.2 w] at hfx
            exact hmw hfx.symm
          exact Finset.mem_sdiff.mpr ⟨hmw_C, hmw_notS⟩
        have hS1 : S.card = 1 := by
          have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
          have hS_le_C : S.card ≤ C.card := Finset.card_le_card hS_sub
          omega
        have hS_eq : S = {u₀} := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
          have : u₀ = x := by rw [hx] at hu₀; exact Finset.mem_singleton.mp hu₀
          rw [hx, this]
        have hdisj : ∀ x, (emptyMatching α).val x ≠ x → μ₀.val x = x := fun _ h ↦ absurd rfl h
        refine ⟨unionDisjoint μ₀ (emptyMatching α) hdisj,
          isKStable_union_of_covers_highDeg p hdeg hmax (isAcceptable_emptyMatching G) hdisj
            fun u hfu _ hdu v hfv huv ↦ ?_⟩
        have huC : u ∈ C := by
          by_contra hu; have := hI_deg u hu; omega
        have hu_eq : u = u₀ := by
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨huC, hfu⟩
          rw [hS_eq] at huS; exact Finset.mem_singleton.mp huS
        subst hu_eq
        by_cases hvC : v ∈ C
        · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hvC, hfv⟩
          rw [hS_eq] at hvS
          exact G.loopless _ (Finset.mem_singleton.mp hvS ▸ huv)
        · exact hexI v hvC huv hfv

end CoreClique

end Roommates
