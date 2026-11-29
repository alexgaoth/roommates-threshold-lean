import RoommatesGraph.Defs
import RoommatesGraph.Mono
import RoommatesGraph.Obstruction
import RoommatesGraph.Upper
import RoommatesGraph.VertexCover

/-!
# Complete multipartite and balanced complete tripartite graphs

* Theorem 6 (`graphThreshold_completeMultipartite_eq_two`): every complete `r`-partite graph
  (`r ≥ 3`, nonempty parts) with a vertex cover of size at most `3` (equivalently, all parts
  except one have total size at most `3`) has stability threshold exactly `2`.
* Theorem 7 (`graphThreshold_completeTripartite_le`, `graphThreshold_completeTripartite_ge`):
  for every `t ≥ 3`, the balanced complete tripartite graph `K_{t,t,t}` satisfies
  `t ≤ graphThreshold (completeTripartite t) ≤ t + 1`.
-/

namespace Roommates

/-- The complete `r`-partite graph with part sizes `a : Fin r → ℕ`. Two vertices are adjacent
iff they belong to different parts. -/
def completeMultipartite {r : ℕ} (a : Fin r → ℕ) : SimpleGraph ((i : Fin r) × Fin (a i)) where
  Adj u v := u.1 ≠ v.1
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance {r : ℕ} (a : Fin r → ℕ) : DecidableRel (completeMultipartite a).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- The balanced complete tripartite graph `K_{t,t,t}` on `Fin 3 × Fin t`. -/
def completeTripartite (t : ℕ) : SimpleGraph (Fin 3 × Fin t) where
  Adj u v := u.1 ≠ v.1
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance (t : ℕ) : DecidableRel (completeTripartite t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

private theorem fin3_add1_ne (r : Fin 3) : r + 1 ≠ r := by revert r; decide
private theorem fin3_add2_ne (r : Fin 3) : r + 2 ≠ r := by revert r; decide
private theorem fin3_add2_ne_add1 (r : Fin 3) : r + 2 ≠ r + 1 := by revert r; decide
private theorem fin3_add2_add1 (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private theorem fin3_ne_cases {r s : Fin 3} (h : r ≠ s) : s = r + 1 ∨ s = r + 2 := by
  revert r s h; decide
private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide

section TriangleLower

/-- Any finite simple graph containing a triangle has stability threshold at least `2`. -/
theorem two_le_graphThreshold_of_triangle {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {u v w : α} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    2 ≤ graphThreshold G := by
  classical
  let b : Fin 3 → α := fun r ↦ match r with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => v
    | ⟨2, _⟩ => w
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hwu_ne : w ≠ u := G.ne_of_adj hwu
  have hb_inj : Function.Injective b := by
    rintro ⟨r, hr⟩ ⟨s, hs⟩ h
    match r, s with
    | 0, 0 => rfl
    | 0, 1 => exact absurd h huv_ne
    | 0, 2 => exact absurd h.symm hwu_ne
    | 1, 0 => exact absurd h.symm huv_ne
    | 1, 1 => rfl
    | 1, 2 => exact absurd h hvw_ne
    | 2, 0 => exact absurd h hwu_ne
    | 2, 1 => exact absurd h.symm hvw_ne
    | 2, 2 => rfl
  let H : SimpleGraph α :=
    { Adj := fun x y ↦ ∃ r s : Fin 3, r ≠ s ∧ x = b r ∧ y = b s
      symm := fun x y ⟨r, s, hrs, hx, hy⟩ ↦ ⟨s, r, hrs.symm, hy, hx⟩
      loopless := fun x ⟨r, s, hrs, hx, hy⟩ ↦ hrs (hb_inj (hx.symm.trans hy)) }
  have hHG : H ≤ G := by
    rintro x y ⟨⟨r, hr⟩, ⟨s, hs⟩, hrs, rfl, rfl⟩
    match r, s with
    | 0, 0 => exact absurd rfl hrs
    | 0, 1 => exact huv
    | 0, 2 => exact hwu.symm
    | 1, 0 => exact huv.symm
    | 1, 1 => exact absurd rfl hrs
    | 1, 2 => exact hvw
    | 2, 0 => exact hwu
    | 2, 1 => exact hvw.symm
    | 2, 2 => exact absurd rfl hrs
  have hH_bb : ∀ r : Fin 3, H.Adj (b r) (b (r + 1)) := fun r ↦
    ⟨r, r + 1, (fin3_add1_ne r).symm, rfl, rfl⟩
  have hH_deg_b : ∀ r : Fin 3, H.degree (b r) = 2 := fun r ↦ by
    have hset : H.neighborFinset (b r) = {b (r + 1), b (r + 2)} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r', s', hrs, hr', rfl⟩
        have hr : r = r' := hb_inj hr'
        subst hr
        rcases fin3_ne_cases hrs with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨r, r + 1, (fin3_add1_ne r).symm, rfl, rfl⟩
        · exact ⟨r, r + 2, (fin3_add2_ne r).symm, rfl, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair]
    exact fun heq ↦ fin3_add2_ne_add1 r (hb_inj heq).symm
  have hH_deg_other : ∀ x, (∀ r, x ≠ b r) → H.degree x = 0 := fun x hx ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    rintro ⟨r, _, _, hxr, _⟩
    exact hx r hxr
  let rfun : α → α → ℕ := fun x y ↦
    if hx : ∃ r, x = b r then
      let r := hx.choose
      if y = b (r + 1) then 1
      else if y = b (r + 2) then 2
      else 3
    else 1
  have hrfun_b : ∀ r y, rfun (b r) y =
      if y = b (r + 1) then 1 else if y = b (r + 2) then 2 else 3 := fun r y ↦ by
    have hx : ∃ r', b r = b r' := ⟨r, rfl⟩
    have hch : hx.choose = r := (hb_inj hx.choose_spec).symm
    simp only [rfun, dif_pos hx, hch]
  let p : GraphProfile H :=
    { rank := rfun
      rank_pos := fun x y _ ↦ by
        simp only [rfun]
        split_ifs <;> omega
      rank_le := fun x y hxy ↦ by
        rcases hxy with ⟨r, s, hrs, rfl, rfl⟩
        rw [hrfun_b, hH_deg_b]
        rcases fin3_ne_cases hrs with rfl | rfl
        · simp
        · have hne : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb_inj h)
          simp [hne]
      rank_inj := fun x y y' hxy hxy' heq ↦ by
        rcases hxy with ⟨r, s, hrs, rfl, rfl⟩
        rcases hxy' with ⟨r', s', hrs', hr', rfl⟩
        have hrr : r = r' := hb_inj hr'
        subst hrr
        rw [hrfun_b, hrfun_b] at heq
        have hne : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb_inj h)
        rcases fin3_ne_cases hrs with rfl | rfl <;> rcases fin3_ne_cases hrs' with rfl | rfl
        · rfl
        · simp [hne] at heq
        · simp [hne] at heq
        · rfl
      rank_self := fun x ↦ by
        by_cases hx : ∃ r, x = b r
        · obtain ⟨r, rfl⟩ := hx
          rw [hrfun_b, hH_deg_b]
          have h1 : b r ≠ b (r + 1) := fun h ↦ fin3_add1_ne r (hb_inj h).symm
          have h2 : b r ≠ b (r + 2) := fun h ↦ fin3_add2_ne r (hb_inj h).symm
          simp [h1, h2]
        · push_neg at hx
          rw [hH_deg_other x hx]
          simp [rfun, hx] }
  have hnoH : ¬ GraphBound H 1 := by
    intro hbound
    obtain ⟨μ, hμ⟩ := hbound p
    refine not_isKStable_of_party H p.rank 1 b hb_inj (fun _ ↦ False) id hH_bb ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ hμ
    · intro r
      show rfun (b r) (b (r + 1)) + 1 ≤ rfun (b r) (b (r + 2))
      rw [hrfun_b, hrfun_b]
      have hne : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb_inj h)
      simp [hne]
    · intro r
      show rfun (b r) (b (r + 2)) + 1 ≤ rfun (b r) (b r)
      rw [hrfun_b, hrfun_b]
      have h1 : b r ≠ b (r + 1) := fun h ↦ fin3_add1_ne r (hb_inj h).symm
      have h2 : b r ≠ b (r + 2) := fun h ↦ fin3_add2_ne r (hb_inj h).symm
      have hne : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb_inj h)
      simp [h1, h2, hne]
    · rintro r y ⟨r', s', _, _, rfl⟩
      exact Or.inl ⟨s', rfl⟩
    · intro _ _ h; exact False.elim h
    · intro _ h; exact False.elim h
    · intro _ h; exact False.elim h
    · intro _ _ h; exact False.elim h
  by_contra hlt
  obtain ⟨hpos, hbound⟩ := graphThreshold_spec G
  have heq : graphThreshold G = 1 := by omega
  rw [heq] at hbound
  exact hnoH (hbound.mono hHG)

end TriangleLower

/-- **Complete multipartite graphs with vertex cover at most 3 have threshold 2.**
If `r ≥ 3`, every part is nonempty, and all parts except some part `i₀` have total size at most
`3`, then `graphThreshold (completeMultipartite a) = 2`. -/
theorem graphThreshold_completeMultipartite_eq_two {r : ℕ} (a : Fin r → ℕ)
    (hr : 3 ≤ r) (hpos : ∀ i, 1 ≤ a i) (i₀ : Fin r)
    (hcover : ∑ i ∈ Finset.univ.erase i₀, a i ≤ 3) :
    graphThreshold (completeMultipartite a) = 2 := by
  apply le_antisymm
  · let S : Finset ((i : Fin r) × Fin (a i)) := Finset.univ.filter (fun v ↦ v.1 ≠ i₀)
    have hS_cover : ∀ u v, (completeMultipartite a).Adj u v → u ∈ S ∨ v ∈ S := fun u v huv ↦ by
      by_cases hu : u.1 = i₀
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hv ↦ huv (hu.trans hv.symm)⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hS_eq : S = (Finset.univ.erase i₀).biUnion
        (fun i ↦ (Finset.univ : Finset (Fin (a i))).map
          ⟨fun j ↦ ⟨i, j⟩, fun _ _ h ↦ by simpa using h⟩) := by
      ext ⟨i, j⟩
      simp [S]
    have hS_card : S.card ≤ 3 := by
      rw [hS_eq, Finset.card_biUnion]
      · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact hcover
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨k, l⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at h1 h2
        obtain ⟨_, h1⟩ := h1
        obtain ⟨_, h2⟩ := h2
        have h1' : i = k := congrArg Sigma.fst h1
        have h2' : j = k := congrArg Sigma.fst h2
        exact hij (h1'.trans h2'.symm)
    exact graphThreshold_le_two_of_vertexCover_le_three (completeMultipartite a) S hS_cover hS_card
  · let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let i2 : Fin r := ⟨2, by omega⟩
    let u : (i : Fin r) × Fin (a i) := ⟨i0, ⟨0, hpos i0⟩⟩
    let v : (i : Fin r) × Fin (a i) := ⟨i1, ⟨0, hpos i1⟩⟩
    let w : (i : Fin r) × Fin (a i) := ⟨i2, ⟨0, hpos i2⟩⟩
    exact two_le_graphThreshold_of_triangle (completeMultipartite a) (u := u) (v := v) (w := w)
      (by simp [completeMultipartite, u, v, i0, i1, Fin.ext_iff])
      (by simp [completeMultipartite, v, w, i1, i2, Fin.ext_iff])
      (by simp [completeMultipartite, w, u, i2, i0, Fin.ext_iff])

section OrientedPads

/-- Constructing a profile with no `k`-stable matching from a 3-party + mated pads + asymmetric
out-neighbour sets of size at least `k - 1`. -/
private theorem not_graphBound_of_oriented_pads {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (hbb : ∀ r, H.Adj (b r) (b (r + 1)))
    (hdeg_b : ∀ r, 2 * k ≤ H.degree (b r))
    (pad : α → Prop)
    (hbn : ∀ r y, H.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (mate : α → α)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ H.Adj x (mate x))
    (hdeg_p : ∀ x, pad x → k ≤ H.degree x)
    (outSet : α → Finset α)
    (hout_sub : ∀ x, pad x → ∀ y ∈ outSet x, H.Adj x y ∧ pad y ∧ y ≠ mate x)
    (hout_card : ∀ x, pad x → k - 1 ≤ (outSet x).card)
    (hout_asym : ∀ x y, pad x → pad y → y ∈ outSet x → x ∉ outSet y) :
    ¬ GraphBound H k := by
  classical
  have hchoose : ∀ x, ∃ S : Finset α, pad x → S ⊆ outSet x ∧ S.card = k - 1 := fun x ↦ by
    by_cases hx : pad x
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hout_card x hx)
      exact ⟨S, fun _ ↦ ⟨hSsub, hScard⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hx⟩
  choose S hS using hchoose
  let partyRest (r : Fin 3) : Finset α :=
    ((H.neighborFinset (b r)).erase (b (r + 1))).erase (b (r + 2))
  have hbb2 : ∀ r, H.Adj (b r) (b (r + 2)) := fun r ↦ by
    have h := (hbb (r + 2)).symm
    rwa [fin3_add2_add1 r] at h
  have hpartyRest_card : ∀ r, (partyRest r).card = H.degree (b r) - 2 := fun r ↦ by
    have hmem1 : b (r + 1) ∈ H.neighborFinset (b r) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hbb r)
    have hne12 : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb h)
    have hmem2 : b (r + 2) ∈ (H.neighborFinset (b r)).erase (b (r + 1)) :=
      Finset.mem_erase.mpr ⟨hne12, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hbb2 r)⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  let padRest (x : α) : Finset α := ((H.neighborFinset x).erase (mate x)) \ S x
  have hS_sub_erase : ∀ x, pad x → S x ⊆ (H.neighborFinset x).erase (mate x) := fun x hx y hy ↦ by
    have hyO := (hS x hx).1 hy
    obtain ⟨hadj, _, hne⟩ := hout_sub x hx y hyO
    exact Finset.mem_erase.mpr ⟨hne, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  have hpadRest_card : ∀ x, pad x → (padRest x).card = H.degree x - k := fun x hx ↦ by
    have hm_mem : mate x ∈ H.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hm x hx).2.2
    have hadd := Finset.card_sdiff_add_card_eq_card (hS_sub_erase x hx)
    rw [Finset.card_erase_of_mem hm_mem, SimpleGraph.card_neighborFinset_eq_degree,
      (hS x hx).2] at hadd
    change (padRest x).card + (k - 1) = H.degree x - 1 at hadd
    have := hdeg_p x hx
    omega
  let partyRank (r : Fin 3) (y : α) : ℕ :=
    if y = b (r + 1) then 1
    else if y = b (r + 2) then k + 1
    else if hy : y ∈ partyRest r then
      let idx := ((partyRest r).equivFin ⟨y, hy⟩).val
      if idx < k - 1 then idx + 2 else idx + 3
    else 0
  let padRank (x y : α) : ℕ :=
    if y = mate x then 1
    else if hyS : y ∈ S x then ((S x).equivFin ⟨y, hyS⟩).val + 2
    else if hyR : y ∈ padRest x then k + 1 + ((padRest x).equivFin ⟨y, hyR⟩).val
    else 0
  let rfun : α → α → ℕ := fun x y ↦
    if y = x then H.degree x + 1
    else if hx : ∃ r, x = b r then partyRank hx.choose y
    else if pad x then padRank x y
    else if hyN : y ∈ H.neighborFinset x then ((H.neighborFinset x).equivFin ⟨y, hyN⟩).val + 1
    else 0
  have hrfun_party : ∀ r y, y ≠ b r → rfun (b r) y = partyRank r y := fun r y hne ↦ by
    have hx : ∃ r', b r = b r' := ⟨r, rfl⟩
    have hch : hx.choose = r := (hb hx.choose_spec).symm
    simp only [rfun, if_neg hne, dif_pos hx, hch]
  have hrfun_pad : ∀ x, pad x → ∀ y, y ≠ x → rfun x y = padRank x y := fun x hx y hne ↦ by
    have hnotb : ¬∃ r, x = b r := fun ⟨r, hr⟩ ↦ hpb x r hx hr
    simp only [rfun, if_neg hne, dif_neg hnotb, if_pos hx]
  let p : GraphProfile H :=
    { rank := rfun
      rank_pos := fun x y hxy ↦ by
        have hne : y ≠ x := (H.ne_of_adj hxy).symm
        by_cases hxb : ∃ r, x = b r
        · obtain ⟨r, rfl⟩ := hxb
          rw [hrfun_party r y hne]
          dsimp only [partyRank]
          by_cases h1 : y = b (r + 1)
          · simp [h1]
          · by_cases h2 : y = b (r + 2)
            · simp only [if_neg h1, if_pos h2]; omega
            · have hyR : y ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩⟩
              simp only [if_neg h1, if_neg h2, dif_pos hyR]
              split_ifs <;> omega
        · by_cases hxp : pad x
          · rw [hrfun_pad x hxp y hne]
            dsimp only [padRank]
            by_cases h1 : y = mate x
            · simp [h1]
            · by_cases h2 : y ∈ S x
              · simp [h1, dif_pos h2]
              · have hyR : y ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1,
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, h2⟩
                simp only [if_neg h1, dif_neg h2, dif_pos hyR]
                omega
          · have hyN : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            simp only [rfun, if_neg hne, dif_neg hxb, if_neg hxp, dif_pos hyN]
            omega
      rank_le := fun x y hxy ↦ by
        have hne : y ≠ x := (H.ne_of_adj hxy).symm
        by_cases hxb : ∃ r, x = b r
        · obtain ⟨r, rfl⟩ := hxb
          have hd := hdeg_b r
          rw [hrfun_party r y hne]
          dsimp only [partyRank]
          by_cases h1 : y = b (r + 1)
          · rw [if_pos h1]; omega
          · by_cases h2 : y = b (r + 2)
            · rw [if_neg h1, if_pos h2]; omega
            · have hyR : y ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩⟩
              simp only [if_neg h1, if_neg h2, dif_pos hyR]
              have hlt := ((partyRest r).equivFin ⟨y, hyR⟩).isLt
              have hc := hpartyRest_card r
              split_ifs <;> omega
        · by_cases hxp : pad x
          · have hd := hdeg_p x hxp
            rw [hrfun_pad x hxp y hne]
            dsimp only [padRank]
            by_cases h1 : y = mate x
            · rw [if_pos h1]; omega
            · by_cases h2 : y ∈ S x
              · simp only [if_neg h1, dif_pos h2]
                have hlt := ((S x).equivFin ⟨y, h2⟩).isLt
                have hc := (hS x hxp).2
                omega
              · have hyR : y ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1,
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, h2⟩
                simp only [if_neg h1, dif_neg h2, dif_pos hyR]
                have hlt := ((padRest x).equivFin ⟨y, hyR⟩).isLt
                have hc := hpadRest_card x hxp
                omega
          · have hyN : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            simp only [rfun, if_neg hne, dif_neg hxb, if_neg hxp, dif_pos hyN]
            have hlt := ((H.neighborFinset x).equivFin ⟨y, hyN⟩).isLt
            have hc := SimpleGraph.card_neighborFinset_eq_degree H x
            omega
      rank_inj := fun x y y' hxy hxy' heq ↦ by
        have hne : y ≠ x := (H.ne_of_adj hxy).symm
        have hne' : y' ≠ x := (H.ne_of_adj hxy').symm
        by_cases hxb : ∃ r, x = b r
        · obtain ⟨r, rfl⟩ := hxb
          rw [hrfun_party r y hne, hrfun_party r y' hne'] at heq
          dsimp only [partyRank] at heq
          by_cases h1 : y = b (r + 1) <;> by_cases h1' : y' = b (r + 1)
          · rw [h1, h1']
          · by_cases h2' : y' = b (r + 2)
            · simp only [if_pos h1, if_neg h1', if_pos h2'] at heq; omega
            · have hyR' : y' ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1',
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩⟩
              simp only [if_pos h1, if_neg h1', if_neg h2', dif_pos hyR'] at heq
              split_ifs at heq <;> omega
          · by_cases h2 : y = b (r + 2)
            · simp only [if_neg h1, if_pos h1', if_pos h2] at heq; omega
            · have hyR : y ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩⟩
              simp only [if_neg h1, if_pos h1', if_neg h2, dif_pos hyR] at heq
              split_ifs at heq <;> omega
          · by_cases h2 : y = b (r + 2) <;> by_cases h2' : y' = b (r + 2)
            · rw [h2, h2']
            · have hyR' : y' ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1',
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩⟩
              simp only [if_neg h1, if_neg h1', if_pos h2, if_neg h2', dif_pos hyR'] at heq
              split_ifs at heq <;> omega
            · have hyR : y ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩⟩
              simp only [if_neg h1, if_neg h1', if_neg h2, if_pos h2', dif_pos hyR] at heq
              split_ifs at heq <;> omega
            · have hyR : y ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩⟩
              have hyR' : y' ∈ partyRest r :=
                Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1',
                  (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩⟩
              simp only [if_neg h1, if_neg h1', if_neg h2, if_neg h2', dif_pos hyR,
                dif_pos hyR'] at heq
              have hval : ((partyRest r).equivFin ⟨y, hyR⟩).val =
                  ((partyRest r).equivFin ⟨y', hyR'⟩).val := by
                split_ifs at heq <;> omega
              exact congrArg Subtype.val ((partyRest r).equivFin.injective (Fin.ext hval))
        · by_cases hxp : pad x
          · rw [hrfun_pad x hxp y hne, hrfun_pad x hxp y' hne'] at heq
            dsimp only [padRank] at heq
            by_cases h1 : y = mate x <;> by_cases h1' : y' = mate x
            · rw [h1, h1']
            · by_cases h2' : y' ∈ S x
              · simp only [if_pos h1, if_neg h1', dif_pos h2'] at heq; omega
              · have hyR' : y' ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1',
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩, h2'⟩
                simp only [if_pos h1, if_neg h1', dif_neg h2', dif_pos hyR'] at heq; omega
            · by_cases h2 : y ∈ S x
              · simp only [if_neg h1, if_pos h1', dif_pos h2] at heq; omega
              · have hyR : y ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1,
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, h2⟩
                simp only [if_neg h1, if_pos h1', dif_neg h2, dif_pos hyR] at heq; omega
            · by_cases h2 : y ∈ S x <;> by_cases h2' : y' ∈ S x
              · simp only [if_neg h1, if_neg h1', dif_pos h2, dif_pos h2'] at heq
                have hval : ((S x).equivFin ⟨y, h2⟩).val = ((S x).equivFin ⟨y', h2'⟩).val := by
                  omega
                exact congrArg Subtype.val ((S x).equivFin.injective (Fin.ext hval))
              · have hyR' : y' ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1',
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩, h2'⟩
                simp only [if_neg h1, if_neg h1', dif_pos h2, dif_neg h2', dif_pos hyR'] at heq
                have hlt := ((S x).equivFin ⟨y, h2⟩).isLt
                have hc := (hS x hxp).2
                omega
              · have hyR : y ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1,
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, h2⟩
                simp only [if_neg h1, if_neg h1', dif_neg h2, dif_pos h2', dif_pos hyR] at heq
                have hlt' := ((S x).equivFin ⟨y', h2'⟩).isLt
                have hc := (hS x hxp).2
                omega
              · have hyR : y ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1,
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, h2⟩
                have hyR' : y' ∈ padRest x :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1',
                    (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'⟩, h2'⟩
                simp only [if_neg h1, if_neg h1', dif_neg h2, dif_neg h2', dif_pos hyR,
                  dif_pos hyR'] at heq
                have hval : ((padRest x).equivFin ⟨y, hyR⟩).val =
                    ((padRest x).equivFin ⟨y', hyR'⟩).val := by omega
                exact congrArg Subtype.val ((padRest x).equivFin.injective (Fin.ext hval))
          · have hyN : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
            have hyN' : y' ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy'
            simp only [rfun, if_neg hne, if_neg hne', dif_neg hxb, if_neg hxp,
              dif_pos hyN, dif_pos hyN'] at heq
            have hval : ((H.neighborFinset x).equivFin ⟨y, hyN⟩).val =
                ((H.neighborFinset x).equivFin ⟨y', hyN'⟩).val := by omega
            exact congrArg Subtype.val ((H.neighborFinset x).equivFin.injective (Fin.ext hval))
      rank_self := fun x ↦ by simp [rfun] }
  intro hbound
  obtain ⟨μ, hμ⟩ := hbound p
  refine not_isKStable_of_party H p.rank k b hb pad mate hbb ?_ ?_ hbn hpb ?_ ?_ ?_ μ hμ
  · intro r
    show rfun (b r) (b (r + 1)) + k ≤ rfun (b r) (b (r + 2))
    have h1 : b (r + 1) ≠ b r := fun h ↦ fin3_add1_ne r (hb h)
    have h2 : b (r + 2) ≠ b r := fun h ↦ fin3_add2_ne r (hb h)
    have h3 : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb h)
    rw [hrfun_party r _ h1, hrfun_party r _ h2]
    dsimp only [partyRank]
    simp only [if_true, if_neg h3]
    omega
  · intro r
    show rfun (b r) (b (r + 2)) + k ≤ rfun (b r) (b r)
    have h2 : b (r + 2) ≠ b r := fun h ↦ fin3_add2_ne r (hb h)
    have h3 : b (r + 2) ≠ b (r + 1) := fun h ↦ fin3_add2_ne_add1 r (hb h)
    rw [hrfun_party r _ h2]
    dsimp only [partyRank, rfun]
    simp only [if_true, if_neg h3]
    have := hdeg_b r; omega
  · intro x hx
    obtain ⟨hpm, hmm, hadj⟩ := hm x hx
    refine ⟨hpm, hmm, hadj, ?_⟩
    show rfun x (mate x) = 1
    rw [hrfun_pad x hx (mate x) (H.ne_of_adj hadj).symm]
    simp [padRank]
  · intro x hx
    show k < rfun x x
    simp only [rfun, if_true]
    have := hdeg_p x hx; omega
  · intro x y hx hxy hne hle
    have hne_yx : y ≠ x := (H.ne_of_adj hxy).symm
    change rfun x y ≤ k at hle
    rw [hrfun_pad x hx y hne_yx] at hle
    dsimp only [padRank] at hle
    have hyS : y ∈ S x := by
      by_contra hy_notS
      have hyR : y ∈ padRest x :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩, hy_notS⟩
      simp only [if_neg hne, dif_neg hy_notS, dif_pos hyR] at hle
      omega
    have hyO : y ∈ outSet x := (hS x hx).1 hyS
    have hyp : pad y := (hout_sub x hx y hyO).2.1
    refine ⟨hyp, ?_⟩
    show k < rfun y x
    rw [hrfun_pad y hyp x (H.ne_of_adj hxy)]
    dsimp only [padRank]
    have hxm : x ≠ mate y := fun h ↦ by
      have := (hm y hyp).2.1
      rw [← h] at this
      exact hne this.symm
    have hx_notS : x ∉ S y := fun h ↦ hout_asym x y hx hyp hyO ((hS y hyp).1 h)
    have hxR : x ∈ padRest y :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxm,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm⟩, hx_notS⟩
    simp only [if_neg hxm, dif_neg hx_notS, dif_pos hxR]
    omega

end OrientedPads

section BalancedTripartite

/-- Every vertex of `K_{t,t,t}` has degree `2 * t`. -/
theorem completeTripartite_degree (t : ℕ) (v : Fin 3 × Fin t) :
    (completeTripartite t).degree v = 2 * t := by
  have hset : (completeTripartite t).neighborFinset v =
      ({v.1 + 1, v.1 + 2} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext ⟨c, j⟩
    simp only [SimpleGraph.mem_neighborFinset, completeTripartite, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
    constructor
    · exact fin3_ne_cases
    · rintro (rfl | rfl)
      · exact (fin3_add1_ne v.1).symm
      · exact (fin3_add2_ne v.1).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_product,
    Finset.card_pair (fin3_add2_ne_add1 v.1).symm, Finset.card_univ, Fintype.card_fin]

/-- Upper bound for `K_{t,t,t}`: since `K_{t,t,t}` is `2t`-regular, `K(K_{t,t,t}) ≤ t + 1`. -/
theorem graphThreshold_completeTripartite_le (t : ℕ) :
    graphThreshold (completeTripartite t) ≤ t + 1 := by
  refine graphThreshold_le (by omega) fun p ↦ ?_
  refine exists_isKStable_of_rank_self_le (completeTripartite t) p.rank (t + 1) p.rank_pos fun i ↦ ?_
  have h1 := p.rank_self i
  have h2 := completeTripartite_degree t i
  omega

private theorem graphThreshold_completeTripartite_ge_odd (m : ℕ) (hm : 1 ≤ m) :
    2 * m + 1 ≤ graphThreshold (completeTripartite (2 * m + 1)) := by
  classical
  let t := 2 * m + 1
  let k := 2 * m
  let G := completeTripartite t
  let b : Fin 3 → Fin 3 × Fin t := fun r ↦ (r, ⟨0, by omega⟩)
  have hb : Function.Injective b := fun r s h ↦ congrArg Prod.fst h
  let pad : Fin 3 × Fin t → Prop := fun x ↦ x.2.val ≠ 0
  let mate : Fin 3 × Fin t → Fin 3 × Fin t := fun ⟨c, j⟩ ↦
    match c with
    | ⟨0, _⟩ => if h : j.val ≤ m then (1, j) else (2, ⟨j.val - m, by omega⟩)
    | ⟨1, _⟩ => if j.val ≤ m then (0, j) else (2, j)
    | ⟨2, _⟩ => if h : j.val ≤ m then (0, ⟨j.val + m, by omega⟩) else (1, j)
  let outSet : Fin 3 × Fin t → Finset (Fin 3 × Fin t) := fun x ↦
    Finset.univ.filter (fun y ↦ y.1 = x.1 + 1 ∧ y.2.val ≠ 0 ∧ y ≠ mate x)
  have hno : ¬ GraphBound G k := by
    refine not_graphBound_of_oriented_pads G (k := k) (by omega) b hb
      (fun r ↦ (fin3_add1_ne r).symm)
      (fun r ↦ by rw [completeTripartite_degree]; omega)
      pad
      (fun r y _ ↦ by
        by_cases hy0 : y.2.val = 0
        · left; exact ⟨y.1, Prod.ext rfl (Fin.ext hy0)⟩
        · right; exact hy0)
      (fun x r hx h ↦ hx (by rw [h]))
      mate
      (fun x hx ↦ by
        rcases x with ⟨⟨c, hc⟩, ⟨j, hj⟩⟩
        change j ≠ 0 at hx
        match c with
        | 0 =>
          by_cases hle : j ≤ m
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle, hx]
            · simp [mate, hle]
            · simp [mate, G, completeTripartite, hle]
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle]; omega
            · simp only [mate, dif_neg hle]
              have hle2 : j - m ≤ m := by omega
              simp only [dif_pos hle2, Prod.mk.injEq, Fin.ext_iff]
              omega
            · simp [mate, G, completeTripartite, hle]
        | 1 =>
          by_cases hle : j ≤ m
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle, hx]
            · simp [mate, hle]
            · simp [mate, G, completeTripartite, hle]
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle, hx]
            · simp [mate, hle]
            · simp [mate, G, completeTripartite, hle]
        | 2 =>
          by_cases hle : j ≤ m
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle]; omega
            · simp only [mate, dif_pos hle]
              have hgt2 : ¬ j + m ≤ m := by omega
              simp only [dif_neg hgt2, Prod.mk.injEq, Fin.ext_iff]
              omega
            · simp [mate, G, completeTripartite, hle]
          · refine ⟨?_, ?_, ?_⟩
            · simp [mate, pad, hle, hx]
            · simp [mate, hle]
            · simp [mate, G, completeTripartite, hle])
      (fun x _ ↦ by rw [completeTripartite_degree]; omega)
      outSet
      (fun x _ y hy ↦ by
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨by show x.1 ≠ y.1; rw [hy.1]; exact (fin3_add1_ne x.1).symm, hy.2.1, hy.2.2⟩)
      (fun x _ ↦ by
        let A : Finset (Fin 3 × Fin t) :=
          (Finset.univ.erase (⟨0, by omega⟩ : Fin t)).map
            ⟨fun j ↦ (x.1 + 1, j), fun _ _ h ↦ by simpa using h⟩
        have hA_card : A.card = 2 * m := by
          simp [A, t]
        have hsub : A.erase (mate x) ⊆ outSet x := by
          intro y hy
          rw [Finset.mem_erase] at hy
          simp only [A, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
            Function.Embedding.coeFn_mk, and_true] at hy
          obtain ⟨hym, j, hj0, rfl⟩ := hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, hym⟩
          exact fun h ↦ hj0 (Fin.ext h)
        have hle := Finset.card_le_card hsub
        have her := Finset.pred_card_le_card_erase (s := A) (a := mate x)
        omega)
      (fun x y _ _ hy hx ↦ by
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy hx
        have h1 : y.1 = x.1 + 1 := hy.1
        have h2 : x.1 = y.1 + 1 := hx.1
        rw [h1] at h2
        have hbad : ∀ c : Fin 3, c ≠ c + 1 + 1 := by decide
        exact hbad x.1 h2)
  by_contra hlt
  change ¬ 2 * m + 1 ≤ graphThreshold G at hlt
  obtain ⟨hpos, hbound⟩ := graphThreshold_spec G
  exact hno (hbound.of_le (k' := k) (by omega))

private theorem graphThreshold_completeTripartite_ge_even (m : ℕ) (hm : 2 ≤ m) :
    2 * m ≤ graphThreshold (completeTripartite (2 * m)) := by
  classical
  let t := 2 * m
  let k := 2 * m - 1
  let G := completeTripartite t
  let iso : Fin 3 × Fin t := (0, ⟨t - 1, by omega⟩)
  let H : SimpleGraph (Fin 3 × Fin t) :=
    { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u ≠ iso ∧ v ≠ iso
      symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩
      loopless := fun _ h ↦ h.1 rfl }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hH_deg : ∀ x, x ≠ iso → 2 * t - 1 ≤ H.degree x := fun x hx ↦ by
    have hsub : (G.neighborFinset x).erase iso ⊆ H.neighborFinset x := fun y hy ↦ by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨hy.2, hx, hy.1⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := iso)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    rw [SimpleGraph.card_neighborFinset_eq_degree, completeTripartite_degree] at h2
    omega
  let b : Fin 3 → Fin 3 × Fin t := fun r ↦ (r, ⟨0, by omega⟩)
  have hb : Function.Injective b := fun r s h ↦ congrArg Prod.fst h
  have hb_ne_iso : ∀ r, b r ≠ iso := fun r h ↦ by
    have := congrArg (fun p : Fin 3 × Fin t ↦ p.2.val) h
    dsimp [b, iso] at this
    omega
  let pad : Fin 3 × Fin t → Prop := fun x ↦ x.2.val ≠ 0 ∧ x ≠ iso
  let mate : Fin 3 × Fin t → Fin 3 × Fin t := fun ⟨c, j⟩ ↦
    match c with
    | ⟨0, _⟩ => if h : j.val ≤ m - 1 then (1, j) else (2, ⟨j.val - (m - 1), by omega⟩)
    | ⟨1, _⟩ => if j.val ≤ m - 1 then (0, j) else (2, j)
    | ⟨2, _⟩ => if h : j.val ≤ m - 1 then (0, ⟨j.val + (m - 1), by omega⟩) else (1, j)
  let rev : Fin 3 × Fin t → Fin 3 × Fin t → Prop := fun x y ↦
    x.1 = 2 ∧ y.1 = 1 ∧ x.2 = y.2 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ m - 1
  let outSet : Fin 3 × Fin t → Finset (Fin 3 × Fin t) := fun x ↦
    Finset.univ.filter (fun y ↦
      H.Adj x y ∧ pad y ∧ y ≠ mate x ∧ ((y.1 = x.1 + 1 ∧ ¬rev y x) ∨ rev x y))
  have hnoH : ¬ GraphBound H k := by
    refine not_graphBound_of_oriented_pads H (k := k) (by omega) b hb
      (fun r ↦ ⟨(fin3_add1_ne r).symm, hb_ne_iso r, hb_ne_iso (r + 1)⟩)
      (fun r ↦ by have := hH_deg (b r) (hb_ne_iso r); omega)
      pad
      (fun r y hy ↦ by
        by_cases hy0 : y.2.val = 0
        · left; exact ⟨y.1, Prod.ext rfl (Fin.ext hy0)⟩
        · right; exact ⟨hy0, hy.2.2⟩)
      (fun x r hx h ↦ hx.1 (by rw [h]))
      mate
      (fun x hx ↦ by
        rcases x with ⟨c, ⟨j, hj⟩⟩
        rcases hx with ⟨hj0, hne_iso⟩
        change j ≠ 0 at hj0
        rcases fin3_cases c with rfl | rfl | rfl
        · have hj_lt : j < t - 1 := by
            by_contra hge
            apply hne_iso
            exact Prod.ext rfl (Fin.ext (show j = t - 1 by omega))
          by_cases hle : j ≤ m - 1
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle, hj0]
            · simp [mate, iso, hle]
            · simp [mate, hle]
            · simp [mate, hle]
            · exact hne_iso
            · simp [mate, iso, hle]
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle]; omega
            · simp [mate, iso, hle]
            · simp only [mate, dif_neg hle]
              have hle2 : j - (m - 1) ≤ m - 1 := by omega
              rw [dif_pos hle2]
              exact Prod.ext rfl (Fin.ext (show j - (m - 1) + (m - 1) = j by omega))
            · simp [mate, hle]
            · exact hne_iso
            · simp [mate, iso, hle]
        · by_cases hle : j ≤ m - 1
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle, hj0]
            · simp only [mate, if_pos hle, iso, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and]
              intro _; omega
            · simp [mate, hle]
            · simp [mate, hle]
            · exact hne_iso
            · simp only [mate, if_pos hle, iso, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and]
              intro _; omega
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle, hj0]
            · simp [mate, iso, hle]
            · simp [mate, hle]
            · simp [mate, hle]
            · exact hne_iso
            · simp [mate, iso, hle]
        · by_cases hle : j ≤ m - 1
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle]; omega
            · simp only [mate, dif_pos hle, iso, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and]
              intro _; omega
            · simp only [mate, dif_pos hle]
              have hgt2 : ¬ j + (m - 1) ≤ m - 1 := by omega
              rw [dif_neg hgt2]
              exact Prod.ext rfl (Fin.ext (show j + (m - 1) - (m - 1) = j by omega))
            · simp [mate, hle]
            · exact hne_iso
            · simp only [mate, dif_pos hle, iso, ne_eq, Prod.mk.injEq, Fin.ext_iff, not_and]
              intro _; omega
          · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [mate, hle, hj0]
            · simp [mate, iso, hle]
            · simp [mate, hle]
            · simp [mate, hle]
            · exact hne_iso
            · simp [mate, iso, hle])
      (fun x hx ↦ by have := hH_deg x hx.2; omega)
      outSet
      (fun x _ y hy ↦ by
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨hy.1, hy.2.1, hy.2.2.1⟩)
      (fun x hx ↦ by
        rcases x with ⟨c, ⟨j, hj⟩⟩
        rcases hx with ⟨hj0, hne_iso⟩
        change j ≠ 0 at hj0
        rcases fin3_cases c with rfl | rfl | rfl
        · let A : Finset (Fin 3 × Fin t) :=
            (Finset.univ.erase (⟨0, by omega⟩ : Fin t)).map
              ⟨fun i ↦ (1, i), fun _ _ h ↦ by simpa using h⟩
          have hA_card : A.card = 2 * m - 1 := by simp [A, t]
          have hsub : A.erase (mate (0, ⟨j, hj⟩)) ⊆ outSet (0, ⟨j, hj⟩) := by
            intro y hy
            rw [Finset.mem_erase] at hy
            simp only [A, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
              Function.Embedding.coeFn_mk, and_true] at hy
            obtain ⟨hym, i, hi0, rfl⟩ := hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hym, Or.inl ⟨rfl, ?_⟩⟩
            · exact ⟨by simp, hne_iso, by simp [iso]⟩
            · exact ⟨fun h ↦ hi0 (Fin.ext h), by simp [iso]⟩
            · intro hr; exact absurd hr.1 (by simp)
          have hle := Finset.card_le_card hsub
          have her := Finset.pred_card_le_card_erase (s := A) (a := mate (0, ⟨j, hj⟩))
          omega
        · let A : Finset (Fin 3 × Fin t) :=
            (Finset.univ.erase (⟨0, by omega⟩ : Fin t)).map
              ⟨fun i ↦ (2, i), fun _ _ h ↦ by simpa using h⟩
          have hA_card : A.card = 2 * m - 1 := by simp [A, t]
          have hsub : A.erase (2, ⟨j, hj⟩) ⊆ outSet (1, ⟨j, hj⟩) := by
            intro y hy
            rw [Finset.mem_erase] at hy
            simp only [A, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
              Function.Embedding.coeFn_mk, and_true] at hy
            obtain ⟨hyj, i, hi0, rfl⟩ := hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
            · exact ⟨by simp, hne_iso, by simp [iso]⟩
            · exact ⟨fun h ↦ hi0 (Fin.ext h), by simp [iso]⟩
            · simp only [mate]
              split_ifs
              · simp
              · exact hyj
            · intro hr
              exact hyj (Prod.ext rfl hr.2.2.1)
          have hle := Finset.card_le_card hsub
          have her := Finset.pred_card_le_card_erase (s := A) (a := (2, ⟨j, hj⟩))
          omega
        · let P0 : Finset (Fin 3 × Fin t) :=
            ((Finset.univ.erase (⟨0, by omega⟩ : Fin t)).erase ⟨t - 1, by omega⟩).map
              ⟨fun i ↦ (0, i), fun _ _ h ↦ by simpa using h⟩
          have hP0_card : P0.card = 2 * m - 2 := by
            have hmem : (⟨t - 1, by omega⟩ : Fin t) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin t) :=
              Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
            rw [Finset.card_map, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          by_cases hle : j ≤ m - 1
          · let B := insert (1, ⟨j, hj⟩) (P0.erase (mate (2, ⟨j, hj⟩)))
            have hnotmem : (1, ⟨j, hj⟩) ∉ P0.erase (mate (2, ⟨j, hj⟩)) := by
              intro hmem
              have h1 := Finset.mem_of_mem_erase hmem
              simp only [P0, Finset.mem_map, Function.Embedding.coeFn_mk] at h1
              obtain ⟨_, _, heq⟩ := h1
              exact absurd (congrArg Prod.fst heq) (by simp)
            have hB_card : B.card = 2 * m - 2 := by
              rw [Finset.card_insert_of_notMem hnotmem]
              have hm_mem : mate (2, ⟨j, hj⟩) ∈ P0 := by
                simp only [mate, dif_pos hle, P0, Finset.mem_map, Finset.mem_erase,
                  Finset.mem_univ, Function.Embedding.coeFn_mk, and_true]
                refine ⟨⟨j + (m - 1), by omega⟩, ⟨?_, ?_⟩, rfl⟩
                · simp [Fin.ext_iff]; omega
                · simp [Fin.ext_iff]; omega
              rw [Finset.card_erase_of_mem hm_mem, hP0_card]
              omega
            have hsub : B ⊆ outSet (2, ⟨j, hj⟩) := by
              intro y hy
              rw [Finset.mem_insert] at hy
              rcases hy with rfl | hy
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, Or.inr ?_⟩
                · exact ⟨by simp, hne_iso, by simp [iso]⟩
                · exact ⟨hj0, by simp [iso]⟩
                · simp [mate, hle]
                · exact ⟨rfl, rfl, rfl, by show 1 ≤ j; omega, hle⟩
              · rw [Finset.mem_erase] at hy
                simp only [P0, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
                  Function.Embedding.coeFn_mk, and_true] at hy
                obtain ⟨hym, i, ⟨hi1, hi0⟩, rfl⟩ := hy
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hym, Or.inl ⟨by simp, ?_⟩⟩
                · exact ⟨by simp, hne_iso, fun h ↦ hi1 (congrArg Prod.snd h)⟩
                · exact ⟨fun h ↦ hi0 (Fin.ext h), fun h ↦ hi1 (congrArg Prod.snd h)⟩
                · intro hr; exact absurd hr.1 (by simp)
            have := Finset.card_le_card hsub
            omega
          · have hsub : P0 ⊆ outSet (2, ⟨j, hj⟩) := by
              intro y hy
              simp only [P0, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
                Function.Embedding.coeFn_mk, and_true] at hy
              obtain ⟨i, ⟨hi1, hi0⟩, rfl⟩ := hy
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, Or.inl ⟨by simp, ?_⟩⟩
              · exact ⟨by simp, hne_iso, fun h ↦ hi1 (congrArg Prod.snd h)⟩
              · exact ⟨fun h ↦ hi0 (Fin.ext h), fun h ↦ hi1 (congrArg Prod.snd h)⟩
              · simp [mate, hle]
              · intro hr; exact absurd hr.1 (by simp)
            have := Finset.card_le_card hsub
            omega)
      (fun x y _ _ hy hx ↦ by
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy hx
        rcases hy.2.2.2 with ⟨h1, hnr1⟩ | hr1 <;> rcases hx.2.2.2 with ⟨h2, hnr2⟩ | hr2
        · rw [h1] at h2
          have hbad : ∀ c : Fin 3, c ≠ c + 1 + 1 := by decide
          exact hbad x.1 h2
        · exact hnr1 hr2
        · exact hnr2 hr1
        · exact absurd (hr1.1.symm.trans hr2.2.1) (by decide))
  by_contra hlt
  change ¬ 2 * m ≤ graphThreshold G at hlt
  obtain ⟨hpos, hbound⟩ := graphThreshold_spec G
  have hboundH : GraphBound H k := (hbound.of_le (k' := k) (by omega)).mono hHG
  exact hnoH hboundH

/-- **Balanced complete tripartite lower bound:** `t ≤ K(K_{t,t,t})` for every `t ≥ 3`. -/
theorem graphThreshold_completeTripartite_ge {t : ℕ} (ht : 3 ≤ t) :
    t ≤ graphThreshold (completeTripartite t) := by
  by_cases heven : t % 2 = 0
  · have ht_eq : t = 2 * (t / 2) := by omega
    rw [ht_eq]
    exact graphThreshold_completeTripartite_ge_even (t / 2) (by omega)
  · have ht_eq : t = 2 * (t / 2) + 1 := by omega
    rw [ht_eq]
    exact graphThreshold_completeTripartite_ge_odd (t / 2) (by omega)

end BalancedTripartite

end Roommates
