import RoommatesGraph.Defs
import RoommatesGraph.Mono
import RoommatesGraph.Obstruction
import RoommatesGraph.Upper
import RoommatesGraph.Multipartite
import RoommatesGraph.EvenDense4
import RoommatesGraph.EvenMultipartite
import RoommatesGraph.ThreeColorableSharp
import RoommatesGraph.EvenTripartite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic

/-!
# Balanced orientations, dense minimum-degree lower bounds, and complete multipartite thresholds (Theorem 42)

We prove a general **Triangle + Pad-Matching obstruction lemma** via balanced graph orientations
(a classical path-flipping orientation lemma `exists_balanced_orientation`: every finite simple
graph `H` admits an asymmetric orientation with `d^+(v) ≥ ⌊deg_H(v) / 2⌋`, derived internally in
the proof from `|d^+(v) - d^-(v)| ≤ 1`), and apply it to obtain universal minimum-degree lower
bounds and exact / narrow-interval thresholds across
dense graphs, complete tripartite graphs, and balanced complete `r`-partite graphs:

* **General obstruction method (`exists_balanced_orientation`, `not_graphBound_of_triangle_pad_matching`,
  `graphThreshold_ge_of_triangle_pad_matching`, `graphThreshold_completeMultipartite_ge_odd`):**
  any graph containing a triangle `b : Fin 3 → α` of degree `≥ 2k` whose complement `P` admits a
  perfect matching `mate` with `deg_{G[P]}(x) ≥ 2k - 1` for all `x ∈ P` satisfies `K(G) ≥ k + 1`.
* **Theorem 42a (`graphThreshold_ge_of_odd_minDeg`):** for every odd-order finite simple graph `G`
  with `|V| + 3 ≤ 2 * d` and `∀ v, d ≤ G.degree v`, `d / 2 ≤ K(G)`.
* **Theorem 42b (`graphThreshold_ge_of_even_minDeg`):** for every nonempty even-order finite simple
  graph `G` with `|V| + 4 ≤ 2 * d` and `∀ v, d ≤ G.degree v`, `(d - 1) / 2 ≤ K(G)`.
* **Theorem 42c (`graphThreshold_regular_dense_sandwich`):** dense `d`-regular threshold sandwich
  of width at most `1` (or `2` when both `|V|` and `d` are even; `|V| + 3 ≤ 2 * d` for odd order,
  `|V| + 4 ≤ 2 * d` for even order).
* **Theorem 42d (`graphThreshold_completeTripartite_eq_of_odd_sum`):** for every `1 ≤ a ≤ b ≤ c`
  with `a + b` odd and (`2 ∣ c ∨ b < c`), `K(K_{a, b, c}) = (a + b + 2) / 2`.
* **Theorem 42e (`graphThreshold_completeTripartite_even_diag_eq`):** resolves the entire 2-parameter
  even diagonal left open by Theorem 41: for every `1 ≤ r ≤ m`, `K(K_{2r, 2m, 2m}) = r + m`.
* **Theorem 42f (`graphThreshold_completeTripartite_even_diag_jump`):** explicit 2-parameter
  parity-jump plateau `K(K_{2r - 1, 2m, 2m}) = r + m = K(K_{2r, 2m, 2m}) < r + m + 1 = K(K_{2r + 1, 2m, 2m})`
  for all `1 ≤ r < m`.
* **Theorem 42g (`graphThreshold_completeTripartite_sandwich_all`):** universal within-1 sandwich
  `max 2 ((a + b) / 2) ≤ K(K_{a, b, c}) ≤ (a + b + 2) / 2` for EVERY complete tripartite graph
  `1 ≤ a ≤ b ≤ c`.
* **Theorem 42h (`graphThreshold_completeQuadripartite_even_eq`):** exact threshold
  `K(K_{2m, 2m, 2m, 2m}) = 3 * m` for every `m ≥ 1`.
* **Theorem 42i (`graphThreshold_completeMultipartite_balanced_even_sandwich`):** universal within-1
  sandwich `(r - 1) * m - 1 ≤ K(K_{(2m)^r}) ≤ (r - 1) * m` for all `r ≥ 3`, `m ≥ 1`.
* **Theorem 42j (`graphThreshold_completeMultipartite_balanced_odd_sandwich`):** universal within-1
  sandwich `(r - 1) * t / 2 ≤ K(K_{t^r}) ≤ (r - 1) * t / 2 + 1` for all `r ≥ 4` and odd `t ≥ 1`.
-/

namespace Roommates

section BalancedOrientation

variable {α : Type*} [Fintype α]

/-- A valid asymmetric orientation of a finite simple graph `H`. -/
private def ValidOri (H : SimpleGraph α) : Type _ :=
  { f : α → α → Bool //
    (∀ u v, f u v = true → H.Adj u v) ∧
    (∀ u v, f u v = true → f v u = false) ∧
    (∀ u v, H.Adj u v → f u v = true ∨ f v u = true) }

private instance [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj] :
    Fintype (ValidOri H) := by
  unfold ValidOri
  infer_instance

private lemma validOri_nonempty (H : SimpleGraph α) [DecidableRel H.Adj] :
    Nonempty (ValidOri H) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨⟨fun u v ↦ decide (H.Adj u v ∧ (e u).val < (e v).val), ?_, ?_, ?_⟩⟩
  · intro u v h
    exact (of_decide_eq_true h).1
  · intro u v h
    have h1 := of_decide_eq_true h
    rw [decide_eq_false_iff_not]
    intro h2
    omega
  · intro u v hadj
    have hne : (e u).val ≠ (e v).val := fun heq ↦ H.ne_of_adj hadj (e.injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact decide_eq_true ⟨hadj, hlt⟩
    · right; exact decide_eq_true ⟨hadj.symm, hgt⟩

private def oriOut (f : α → α → Bool) (v : α) : ℕ :=
  (Finset.univ.filter fun w ↦ f v w = true).card

private def oriIn (f : α → α → Bool) (v : α) : ℕ :=
  (Finset.univ.filter fun w ↦ f w v = true).card

private def oriImbal (f : α → α → Bool) (v : α) : ℤ :=
  (oriOut f v : ℤ) - (oriIn f v : ℤ)

private def oriPot (f : α → α → Bool) : ℕ :=
  ∑ v : α, (oriImbal f v).natAbs ^ 2

private lemma oriOut_add_oriIn [DecidableEq α] {H : SimpleGraph α} [DecidableRel H.Adj]
    (f : ValidOri H) (v : α) :
    oriOut f.1 v + oriIn f.1 v = H.degree v := by
  rw [oriOut, oriIn, ← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h | h)
      · exact f.2.1 v w h
      · exact (f.2.1 w v h).symm
    · exact f.2.2.2 v w
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := f.2.2.1 v w h1
    rw [h2] at this
    exact Bool.noConfusion this

private def revOri {H : SimpleGraph α} (f : ValidOri H) : ValidOri H :=
  ⟨fun u v ↦ f.1 v u,
   fun u v h ↦ (f.2.1 v u h).symm,
   fun u v h ↦ f.2.2.1 v u h,
   fun u v hadj ↦ (f.2.2.2 u v hadj).symm⟩

private lemma oriImbal_revOri {H : SimpleGraph α} (f : ValidOri H) (v : α) :
    oriImbal (revOri f).1 v = - oriImbal f.1 v := by
  simp only [oriImbal, oriOut, oriIn, revOri]
  omega

private lemma oriPot_revOri {H : SimpleGraph α} (f : ValidOri H) :
    oriPot (revOri f).1 = oriPot f.1 := by
  unfold oriPot
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [oriImbal_revOri, Int.natAbs_neg]

private def flipEdgeFn [DecidableEq α] (f : α → α → Bool) (a b : α) : α → α → Bool :=
  fun u v ↦ if u = a ∧ v = b then false else if u = b ∧ v = a then true else f u v

private def flipEdge [DecidableEq α] {H : SimpleGraph α} (f : ValidOri H) (a b : α)
    (hab : f.1 a b = true) : ValidOri H := by
  have hadj : H.Adj a b := f.2.1 a b hab
  have hne : a ≠ b := H.ne_of_adj hadj
  refine ⟨flipEdgeFn f.1 a b, ?_, ?_, ?_⟩
  · intro u v h
    simp only [flipEdgeFn] at h
    by_cases h1 : u = a ∧ v = b
    · simp [h1] at h
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩; exact hadj.symm
      · simp [h1, h2] at h; exact f.2.1 u v h
  · intro u v h
    simp only [flipEdgeFn] at h ⊢
    by_cases h1 : u = a ∧ v = b
    · simp [h1] at h
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · simp [h1, h2] at h
        have hba : ¬(v = a ∧ u = b) := fun h' ↦ h2 ⟨h'.2, h'.1⟩
        have hab' : ¬(v = b ∧ u = a) := fun h' ↦ h1 ⟨h'.2, h'.1⟩
        simp [hba, hab', f.2.2.1 u v h]
  · intro u v huv
    simp only [flipEdgeFn]
    by_cases h1 : u = a ∧ v = b
    · right; rcases h1 with ⟨rfl, rfl⟩; simp [hne.symm]
    · by_cases h2 : u = b ∧ v = a
      · left; rcases h2 with ⟨rfl, rfl⟩; simp [hne.symm]
      · have h3 : ¬(v = a ∧ u = b) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h4 : ¬(v = b ∧ u = a) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
        exact f.2.2.2 u v huv

private lemma oriOut_flipEdge [DecidableEq α] {H : SimpleGraph α} (f : ValidOri H) (a b : α)
    (hab : f.1 a b = true) (v : α) :
    oriOut (flipEdge f a b hab).1 v =
      if v = a then oriOut f.1 a - 1 else if v = b then oriOut f.1 b + 1 else oriOut f.1 v := by
  have hne : a ≠ b := H.ne_of_adj (f.2.1 a b hab)
  have hba : f.1 b a = false := f.2.2.1 a b hab
  unfold oriOut flipEdge flipEdgeFn
  dsimp only
  by_cases hva : v = a
  · rw [if_pos hva, hva]
    have hset : (Finset.univ.filter fun w ↦ (if a = a ∧ w = b then false
        else if a = b ∧ w = a then true else f.1 a w) = true) =
        (Finset.univ.filter fun w ↦ f.1 a w = true).erase b := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases hwb : w = b
      · rw [hwb]; simp
      · simp [hwb, hne]
    have hmem : b ∈ (Finset.univ.filter fun w ↦ f.1 a w = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [hset, Finset.card_erase_of_mem hmem]
  · rw [if_neg hva]
    by_cases hvb : v = b
    · rw [if_pos hvb, hvb]
      have hset : (Finset.univ.filter fun w ↦ (if b = a ∧ w = b then false
          else if b = b ∧ w = a then true else f.1 b w) = true) =
          insert a (Finset.univ.filter fun w ↦ f.1 b w = true) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hwa : w = a
        · rw [hwa]; simp [hne.symm]
        · simp [hwa, hne.symm]
      rw [hset, Finset.card_insert_of_notMem]
      simp [hba]
    · rw [if_neg hvb]
      congr 1; ext w; simp [hva, hvb]

private lemma oriIn_flipEdge [DecidableEq α] {H : SimpleGraph α} (f : ValidOri H) (a b : α)
    (hab : f.1 a b = true) (v : α) :
    oriIn (flipEdge f a b hab).1 v =
      if v = a then oriIn f.1 a + 1 else if v = b then oriIn f.1 b - 1 else oriIn f.1 v := by
  have hne : a ≠ b := H.ne_of_adj (f.2.1 a b hab)
  have hba : f.1 b a = false := f.2.2.1 a b hab
  unfold oriIn flipEdge flipEdgeFn
  dsimp only
  by_cases hva : v = a
  · rw [if_pos hva, hva]
    have hset : (Finset.univ.filter fun w ↦ (if w = a ∧ a = b then false
        else if w = b ∧ a = a then true else f.1 w a) = true) =
        insert b (Finset.univ.filter fun w ↦ f.1 w a = true) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hwb : w = b
      · rw [hwb]; simp [hne]
      · simp [hwb, hne]
    rw [hset, Finset.card_insert_of_notMem]
    simp [hba]
  · rw [if_neg hva]
    by_cases hvb : v = b
    · rw [if_pos hvb, hvb]
      have hset : (Finset.univ.filter fun w ↦ (if w = a ∧ b = b then false
          else if w = b ∧ b = a then true else f.1 w b) = true) =
          (Finset.univ.filter fun w ↦ f.1 w b = true).erase a := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        by_cases hwa : w = a
        · rw [hwa]; simp
        · simp [hwa, hne.symm]
      have hmem : a ∈ (Finset.univ.filter fun w ↦ f.1 w b = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [hset, Finset.card_erase_of_mem hmem]
    · rw [if_neg hvb]
      congr 1; ext w; simp [hva, hvb]

private lemma oriImbal_flipEdge [DecidableEq α] {H : SimpleGraph α} (f : ValidOri H) (a b : α)
    (hab : f.1 a b = true) (v : α) :
    oriImbal (flipEdge f a b hab).1 v =
      if v = a then oriImbal f.1 a - 2 else if v = b then oriImbal f.1 b + 2 else oriImbal f.1 v := by
  have hout_pos : 1 ≤ oriOut f.1 a :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hin_pos : 1 ≤ oriIn f.1 b :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  unfold oriImbal
  rw [oriOut_flipEdge, oriIn_flipEdge]
  split_ifs <;> omega

private lemma exists_flip_chain [DecidableEq α] {H : SimpleGraph α} (f : ValidOri H) :
    ∀ (L : List α) (u w : α),
      L.Nodup →
      L.head? = some u →
      L.getLast? = some w →
      L.IsChain (fun x y ↦ f.1 x y = true) →
      u ≠ w →
      ∃ g : ValidOri H,
        oriImbal g.1 u = oriImbal f.1 u - 2 ∧
        oriImbal g.1 w = oriImbal f.1 w + 2 ∧
        (∀ v, v ≠ u → v ≠ w → oriImbal g.1 v = oriImbal f.1 v)
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [_], u, w, _, hhead, hlast, _, hne => by
    simp at hhead hlast
    exact absurd (hhead.symm.trans hlast) hne
  | [x, y], u, w, _, hhead, hlast, hch, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    rw [List.isChain_cons_cons] at hch
    subst hhead; subst hlast
    refine ⟨flipEdge f x y hch.1, ?_, ?_, ?_⟩
    · rw [oriImbal_flipEdge]; simp
    · rw [oriImbal_flipEdge]; simp [hne.symm]
    · intro v hvu hvw; rw [oriImbal_flipEdge]; simp [hvu, hvw]
  | x :: y :: z :: rest, u, w, hnd, hhead, hlast, hch, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨hxy, hch_tail⟩
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_notMem, hnd_tail⟩
    let f1 := flipEdge f x y hxy
    have hch1 : (y :: z :: rest).IsChain (fun a b ↦ f1.1 a b = true) := by
      have haux : ∀ (M : List α), (∀ a ∈ M, a ≠ x) →
          M.IsChain (fun a b ↦ f.1 a b = true) → M.IsChain (fun a b ↦ f1.1 a b = true) := by
        intro M
        induction M with
        | nil => intros; exact List.IsChain.nil
        | cons a tl ih =>
          intro hax hcm
          cases tl with
          | nil => exact List.isChain_singleton a
          | cons b tl' =>
            rw [List.isChain_cons_cons] at hcm ⊢
            refine ⟨?_, ih (fun c hc ↦ hax c (List.mem_cons_of_mem a hc)) hcm.2⟩
            have ha_ne : a ≠ x := hax a (List.mem_cons_self ..)
            have hb_ne : b ≠ x := hax b (List.mem_cons_of_mem a (List.mem_cons_self ..))
            simp only [f1, flipEdge, flipEdgeFn, ha_ne, hb_ne, false_and, and_false, ↓reduceIte]
            exact hcm.1
      exact haux (y :: z :: rest) (fun a ha hax ↦ hx_notMem (hax ▸ ha)) hch_tail
    have hlast_tail : (y :: z :: rest).getLast? = some w := by
      simpa using hlast
    have hyw : y ≠ w := by
      intro heq
      have hmem_w : w ∈ z :: rest := by
        have hgl : (z :: rest).getLast? = some w := by simpa using hlast_tail
        exact List.mem_of_getLast? hgl
      rw [List.nodup_cons] at hnd_tail
      exact hnd_tail.1 (heq ▸ hmem_w)
    obtain ⟨g, hgy, hgw, hgother⟩ :=
      exists_flip_chain f1 (y :: z :: rest) y w hnd_tail rfl hlast_tail hch1 hyw
    have hxy_ne : x ≠ y := H.ne_of_adj (f.2.1 x y hxy)
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [hgother x hxy_ne hne, oriImbal_flipEdge]; simp
    · rw [hgw, oriImbal_flipEdge]; simp [hne.symm, hyw.symm]
    · intro v hvx hvw
      by_cases hvy : v = y
      · subst hvy
        rw [hgy, oriImbal_flipEdge]
        simp [hxy_ne.symm]
      · rw [hgother v hvy hvw, oriImbal_flipEdge]
        simp [hvx, hvy]

omit [Fintype α] in
private lemma exists_nodup_chain_of_reflTransGen {r : α → α → Prop} {u w : α}
    (h : Relation.ReflTransGen r u w) :
    ∃ L : List α, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some w ∧ L.IsChain r := by
  classical
  have hex : ∃ n, ∃ L : List α, L.length = n ∧ L.head? = some u ∧ L.getLast? = some w ∧
      L.IsChain r := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨1, [w], rfl, rfl, rfl, List.isChain_singleton w⟩
    | @head a b hab _ ih =>
      obtain ⟨n, L, _, hhd, hlt, hch⟩ := ih
      cases L with
      | nil => simp at hhd
      | cons b' tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        refine ⟨(a :: b' :: tl).length, a :: b' :: tl, rfl, rfl, ?_, ?_⟩
        · simpa using hlt
        · rw [List.isChain_cons_cons]; exact ⟨hab, hch⟩
  let n0 := Nat.find hex
  obtain ⟨L, hlen, hhd, hlt, hch⟩ := Nat.find_spec hex
  refine ⟨L, ?_, hhd, hlt, hch⟩
  by_contra hdup
  rw [List.nodup_iff_injective_getElem] at hdup
  have hex_dup : ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), L[i] = L[j] ∧ i ≠ j := by
    by_contra hno
    apply hdup
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    by_contra hne
    exact hno ⟨i, j, hi, hj, hij, hne⟩
  obtain ⟨i, j, hi, hj, hij_eq, hij_ne⟩ := hex_dup
  wlog hij : i < j generalizing i j
  · exact this j i hj hi hij_eq.symm hij_ne.symm (by omega)
  let L' : List α := L.take i ++ L.drop j
  have hlen' : L'.length < n0 := by
    simp only [L', List.length_append, List.length_take, List.length_drop]
    omega
  have hdrop_ne : L.drop j ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp at this
    omega
  have hdrop_head : (L.drop j).head? = some L[j] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hj]
  have hhd' : L'.head? = some u := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [L', List.take_zero, List.nil_append, hdrop_head]
      rw [← hij_eq]
      have h0 : L.head? = some L[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
      exact h0.symm.trans hhd
    · have htake_ne : L.take i ≠ [] := by
        intro heq
        have hlen0 : (L.take i).length = 0 := by rw [heq]; rfl
        rw [List.length_take] at hlen0
        omega
      rw [List.head?_append_of_ne_nil _ htake_ne]
      have h0lt : 0 < i := by omega
      have h0L : 0 < L.length := Nat.lt_trans h0lt hi
      rw [List.head?_eq_getElem?, List.getElem?_take_of_lt h0lt, List.getElem?_eq_getElem h0L]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0L] at hhd
      exact hhd
  have hlt' : L'.getLast? = some w := by
    rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
    rw [← hlt]
    cases hdj : L.drop j with
    | nil => exact absurd hdj hdrop_ne
    | cons _ _ =>
      have hsp : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      conv_rhs => rw [hsp]
      rw [List.getLast?_append_of_ne_nil _ (by rw [hdj]; simp), hdj]
  have hch' : L'.IsChain r := by
    rw [List.isChain_iff_getElem] at hch ⊢
    intro idx hidx
    have hL'_len : L'.length = i + (L.length - j) := by
      simp only [L', List.length_append, List.length_take, List.length_drop]; omega
    have hget : ∀ k (hk : k < L'.length),
        L'[k] = if hki : k < i then L[k]'(by omega) else L[j + (k - i)]'(by omega) := by
      intro k hk
      simp only [L']
      by_cases hki : k < i
      · rw [dif_pos hki, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dif_neg hki, List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    rw [hget idx (by omega), hget (idx + 1) hidx]
    by_cases h1 : idx + 1 < i
    · rw [dif_pos (by omega), dif_pos h1]
      exact hch idx (by omega)
    · by_cases h2 : idx < i
      · rw [dif_pos h2, dif_neg h1]
        have hzero : j + (idx + 1 - i) = j := by omega
        have heq1 : L[j + (idx + 1 - i)]'(by omega) = L[i]'hi := by
          simp only [hzero]; exact hij_eq.symm
        rw [heq1]
        have h3 := hch idx (by omega)
        convert h3 using 2; omega
      · rw [dif_neg h2, dif_neg h1]
        have h3 := hch (j + (idx - i)) (by omega)
        convert h3 using 2; omega
  exact Nat.find_min hex hlen' ⟨L', rfl, hhd', hlt', hch'⟩

/-- **Balanced orientation theorem.** Every finite simple graph `H` admits an asymmetric
orientation `dir : α → α → Bool` in which every vertex `v` satisfies
`H.degree v / 2 ≤ d^+(v)` (the proof internally establishes `|d^+(v) - d^-(v)| ≤ 1`; the exported
conclusion exposes the out-degree lower bound `H.degree v / 2 ≤ d^+(v)`). -/
theorem exists_balanced_orientation [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ dir : α → α → Bool,
      (∀ u v, dir u v = true → H.Adj u v) ∧
      (∀ u v, dir u v = true → dir v u = false) ∧
      (∀ u v, H.Adj u v → dir u v = true ∨ dir v u = true) ∧
      (∀ v, H.degree v / 2 ≤ (Finset.univ.filter fun w ↦ dir v w = true).card) := by
  classical
  haveI : Nonempty (ValidOri H) := validOri_nonempty H
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (ValidOri H))
    (fun f ↦ oriPot f.1) Finset.univ_nonempty
  have hstep : ∀ (f : ValidOri H), (∀ g : ValidOri H, oriPot f.1 ≤ oriPot g.1) →
      ∀ u₀ : α, oriImbal f.1 u₀ ≤ 1 := by
    intro f hf_min u₀
    by_contra hgt
    have hu₀ : 2 ≤ oriImbal f.1 u₀ := by omega
    let R : Finset α := Finset.univ.filter fun v ↦
      Relation.ReflTransGen (fun x y ↦ f.1 x y = true) u₀ v
    have hu₀R : u₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hclosed : ∀ x ∈ R, ∀ y, f.1 x y = true → y ∈ R := by
      intro x hx y hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2 hxy⟩
    have hsum_le : ∑ x ∈ R, oriOut f.1 x ≤ ∑ y ∈ R, oriIn f.1 y := by
      have h1 : ∑ x ∈ R, oriOut f.1 x =
          ((R ×ˢ R).filter fun p ↦ f.1 p.1 p.2 = true).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [oriOut, Finset.card_filter]
        refine (Finset.sum_subset (Finset.subset_univ R) fun y _ hyR ↦ ?_).symm
        by_cases hxy : f.1 x y = true
        · exact absurd (hclosed x hx y hxy) hyR
        · simp [hxy]
      have h2 : ((R ×ˢ R).filter fun p ↦ f.1 p.1 p.2 = true).card ≤
          ∑ y ∈ R, oriIn f.1 y := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [oriIn, Finset.card_filter]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ R)
      exact h1.le.trans h2
    have hsum_imbal : ∑ x ∈ R, oriImbal f.1 x ≤ 0 := by
      simp only [oriImbal, Finset.sum_sub_distrib]
      have : (∑ x ∈ R, (oriOut f.1 x : ℤ)) ≤ ∑ y ∈ R, (oriIn f.1 y : ℤ) := by
        exact_mod_cast hsum_le
      omega
    have hex_neg : ∃ w₀ ∈ R, oriImbal f.1 w₀ ≤ -1 := by
      by_contra hno
      push_neg at hno
      have hge0 : ∀ x ∈ R, 0 ≤ oriImbal f.1 x := fun x hx ↦ by have := hno x hx; omega
      have hsplit : oriImbal f.1 u₀ + ∑ x ∈ R.erase u₀, oriImbal f.1 x =
          ∑ x ∈ R, oriImbal f.1 x :=
        Finset.add_sum_erase R (fun x ↦ oriImbal f.1 x) hu₀R
      have hrest : 0 ≤ ∑ x ∈ R.erase u₀, oriImbal f.1 x :=
        Finset.sum_nonneg fun x hx ↦ hge0 x (Finset.mem_of_mem_erase hx)
      omega
    obtain ⟨w₀, hw₀R, hw₀_le⟩ := hex_neg
    have huw_ne : u₀ ≠ w₀ := by intro heq; subst heq; omega
    obtain ⟨L, hnd, hhd, hlt, hch⟩ :=
      exists_nodup_chain_of_reflTransGen (Finset.mem_filter.mp hw₀R).2
    obtain ⟨g, hgu, hgw, hgother⟩ := exists_flip_chain f L u₀ w₀ hnd hhd hlt hch huw_ne
    have hpot_lt : oriPot g.1 < oriPot f.1 := by
      unfold oriPot
      have h1 : ∑ v : α, (oriImbal g.1 v).natAbs ^ 2 =
          (oriImbal g.1 u₀).natAbs ^ 2 + (oriImbal g.1 w₀).natAbs ^ 2 +
          ∑ v ∈ (Finset.univ.erase u₀).erase w₀, (oriImbal g.1 v).natAbs ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w₀⟩),
            Nat.add_assoc]
      have h2 : ∑ v : α, (oriImbal f.1 v).natAbs ^ 2 =
          (oriImbal f.1 u₀).natAbs ^ 2 + (oriImbal f.1 w₀).natAbs ^ 2 +
          ∑ v ∈ (Finset.univ.erase u₀).erase w₀, (oriImbal f.1 v).natAbs ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w₀⟩),
            Nat.add_assoc]
      have hrest_eq : ∑ v ∈ (Finset.univ.erase u₀).erase w₀, (oriImbal g.1 v).natAbs ^ 2 =
          ∑ v ∈ (Finset.univ.erase u₀).erase w₀, (oriImbal f.1 v).natAbs ^ 2 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvw : v ≠ w₀ := (Finset.mem_erase.mp hv).1
        have hvu : v ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
        rw [hgother v hvu hvw]
      have hdrop_u : (oriImbal g.1 u₀).natAbs ^ 2 < (oriImbal f.1 u₀).natAbs ^ 2 := by
        rw [hgu]
        have hlt_abs : (oriImbal f.1 u₀ - 2).natAbs < (oriImbal f.1 u₀).natAbs := by omega
        exact Nat.pow_lt_pow_left hlt_abs (by omega)
      have hle_w : (oriImbal g.1 w₀).natAbs ^ 2 ≤ (oriImbal f.1 w₀).natAbs ^ 2 := by
        rw [hgw]
        have hle_abs : (oriImbal f.1 w₀ + 2).natAbs ≤ (oriImbal f.1 w₀).natAbs := by omega
        exact Nat.pow_le_pow_left hle_abs 2
      omega
    exact absurd (hf_min g) (by omega)
  have hle1 : ∀ v, oriImbal f₀.1 v ≤ 1 := hstep f₀ (fun g ↦ hf₀_min g (Finset.mem_univ g))
  have hge_neg1 : ∀ v, -1 ≤ oriImbal f₀.1 v := by
    intro v
    have hrev_min : ∀ g : ValidOri H, oriPot (revOri f₀).1 ≤ oriPot g.1 := fun g ↦ by
      rw [oriPot_revOri]; exact hf₀_min g (Finset.mem_univ g)
    have h1 := hstep (revOri f₀) hrev_min v
    rw [oriImbal_revOri] at h1
    omega
  refine ⟨f₀.1, f₀.2.1, f₀.2.2.1, f₀.2.2.2, ?_⟩
  intro v
  have hsum := oriOut_add_oriIn f₀ v
  have hlow := hge_neg1 v
  unfold oriImbal at hlow
  change H.degree v / 2 ≤ oriOut f₀.1 v
  omega
/-! ### Part 2: 4-block strict ranking builder and Triangle + Pad-Matching Lower Bound -/

omit [Fintype α] in
private lemma exists_fourBlock_ranking [DecidableEq α]
    {N B₁ B₂ B₃ B₄ : Finset α}
    (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃) (h14 : Disjoint B₁ B₄)
    (h23 : Disjoint B₂ B₃) (h24 : Disjoint B₂ B₄) (h34 : Disjoint B₃ B₄)
    (hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ = N) :
    ∃ r : α → ℕ,
      (∀ w ∈ N, 1 ≤ r w ∧ r w ≤ N.card) ∧
      (∀ w ∉ N, r w = N.card + 1) ∧
      (∀ w₁ ∈ N, ∀ w₂ ∈ N, r w₁ = r w₂ → w₁ = w₂) ∧
      (∀ w ∈ B₁, 1 ≤ r w ∧ r w ≤ B₁.card) ∧
      (∀ w ∈ B₂, B₁.card + 1 ≤ r w ∧ r w ≤ B₁.card + B₂.card) ∧
      (∀ w ∈ B₃, B₁.card + B₂.card + 1 ≤ r w ∧ r w ≤ B₁.card + B₂.card + B₃.card) ∧
      (∀ w ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r w ∧ r w ≤ N.card) := by
  classical
  have hcard : B₁.card + B₂.card + B₃.card + B₄.card = N.card := by
    rw [← hun, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint h12]
    · exact Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
  let e₁ : {w // w ∈ B₁} ≃ Fin B₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
  let e₂ : {w // w ∈ B₂} ≃ Fin B₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
  let e₃ : {w // w ∈ B₃} ≃ Fin B₃.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₃)
  let e₄ : {w // w ∈ B₄} ≃ Fin B₄.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₄)
  let r : α → ℕ := fun w ↦
    if h1 : w ∈ B₁ then 1 + (e₁ ⟨w, h1⟩).val
    else if h2 : w ∈ B₂ then 1 + B₁.card + (e₂ ⟨w, h2⟩).val
    else if h3 : w ∈ B₃ then 1 + B₁.card + B₂.card + (e₃ ⟨w, h3⟩).val
    else if h4 : w ∈ B₄ then 1 + B₁.card + B₂.card + B₃.card + (e₄ ⟨w, h4⟩).val
    else N.card + 1
  have hr1 : ∀ w (hw : w ∈ B₁), r w = 1 + (e₁ ⟨w, hw⟩).val := fun w hw ↦ by
    simp only [r, dif_pos hw]
  have hr2 : ∀ w (hw : w ∈ B₂), r w = 1 + B₁.card + (e₂ ⟨w, hw⟩).val := fun w hw ↦ by
    have hn1 : w ∉ B₁ := fun h ↦ Finset.disjoint_left.mp h12 h hw
    simp only [r, dif_neg hn1, dif_pos hw]
  have hr3 : ∀ w (hw : w ∈ B₃), r w = 1 + B₁.card + B₂.card + (e₃ ⟨w, hw⟩).val := fun w hw ↦ by
    have hn1 : w ∉ B₁ := fun h ↦ Finset.disjoint_left.mp h13 h hw
    have hn2 : w ∉ B₂ := fun h ↦ Finset.disjoint_left.mp h23 h hw
    simp only [r, dif_neg hn1, dif_neg hn2, dif_pos hw]
  have hr4 : ∀ w (hw : w ∈ B₄),
      r w = 1 + B₁.card + B₂.card + B₃.card + (e₄ ⟨w, hw⟩).val := fun w hw ↦ by
    have hn1 : w ∉ B₁ := fun h ↦ Finset.disjoint_left.mp h14 h hw
    have hn2 : w ∉ B₂ := fun h ↦ Finset.disjoint_left.mp h24 h hw
    have hn3 : w ∉ B₃ := fun h ↦ Finset.disjoint_left.mp h34 h hw
    simp only [r, dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos hw]
  have hb1 : ∀ w ∈ B₁, 1 ≤ r w ∧ r w ≤ B₁.card := fun w hw ↦ by
    rw [hr1 w hw]; have := (e₁ ⟨w, hw⟩).isLt; omega
  have hb2 : ∀ w ∈ B₂, B₁.card + 1 ≤ r w ∧ r w ≤ B₁.card + B₂.card := fun w hw ↦ by
    rw [hr2 w hw]; have := (e₂ ⟨w, hw⟩).isLt; omega
  have hb3 : ∀ w ∈ B₃, B₁.card + B₂.card + 1 ≤ r w ∧ r w ≤ B₁.card + B₂.card + B₃.card :=
    fun w hw ↦ by rw [hr3 w hw]; have := (e₃ ⟨w, hw⟩).isLt; omega
  have hb4 : ∀ w ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r w ∧ r w ≤ N.card := fun w hw ↦ by
    rw [hr4 w hw]; have := (e₄ ⟨w, hw⟩).isLt; omega
  refine ⟨r, ?_, ?_, ?_, hb1, hb2, hb3, hb4⟩
  · intro w hw
    rw [← hun] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with ((h | h) | h) | h
    · have := hb1 w h; omega
    · have := hb2 w h; omega
    · have := hb3 w h; omega
    · have := hb4 w h; omega
  · intro w hw
    rw [← hun] at hw
    simp only [Finset.mem_union, not_or] at hw
    simp only [r, dif_neg hw.1.1.1, dif_neg hw.1.1.2, dif_neg hw.1.2, dif_neg hw.2]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [← hun] at hw₁ hw₂
    simp only [Finset.mem_union] at hw₁ hw₂
    rcases hw₁ with ((h1 | h1) | h1) | h1 <;> rcases hw₂ with ((h2 | h2) | h2) | h2
    · rw [hr1 w₁ h1, hr1 w₂ h2] at heq
      have hv : (e₁ ⟨w₁, h1⟩).val = (e₁ ⟨w₂, h2⟩).val := by omega
      exact congrArg Subtype.val (e₁.injective (Fin.ext hv))
    · have := hb1 w₁ h1; have := hb2 w₂ h2; omega
    · have := hb1 w₁ h1; have := hb3 w₂ h2; omega
    · have := hb1 w₁ h1; have := hb4 w₂ h2; omega
    · have := hb2 w₁ h1; have := hb1 w₂ h2; omega
    · rw [hr2 w₁ h1, hr2 w₂ h2] at heq
      have hv : (e₂ ⟨w₁, h1⟩).val = (e₂ ⟨w₂, h2⟩).val := by omega
      exact congrArg Subtype.val (e₂.injective (Fin.ext hv))
    · have := hb2 w₁ h1; have := hb3 w₂ h2; omega
    · have := hb2 w₁ h1; have := hb4 w₂ h2; omega
    · have := hb3 w₁ h1; have := hb1 w₂ h2; omega
    · have := hb3 w₁ h1; have := hb2 w₂ h2; omega
    · rw [hr3 w₁ h1, hr3 w₂ h2] at heq
      have hv : (e₃ ⟨w₁, h1⟩).val = (e₃ ⟨w₂, h2⟩).val := by omega
      exact congrArg Subtype.val (e₃.injective (Fin.ext hv))
    · have := hb3 w₁ h1; have := hb4 w₂ h2; omega
    · have := hb4 w₁ h1; have := hb1 w₂ h2; omega
    · have := hb4 w₁ h1; have := hb2 w₂ h2; omega
    · have := hb4 w₁ h1; have := hb3 w₂ h2; omega
    · rw [hr4 w₁ h1, hr4 w₂ h2] at heq
      have hv : (e₄ ⟨w₁, h1⟩).val = (e₄ ⟨w₂, h2⟩).val := by omega
      exact congrArg Subtype.val (e₄.injective (Fin.ext hv))

private lemma fin3_add1_ne_add2_bo (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private lemma fin3_add2_add1_bo (r : Fin 3) : r + 2 + 1 = r := by revert r; decide

/-- **General Triangle + Pad-Matching Lower Bound (structure/obstruction lemma).**
If `G` contains a triangle `b : Fin 3 → α` with `G.degree (b r) ≥ 2 * k`, and the complement
`P = {v | ∀ r, v ≠ b r}` admits a perfect matching `mate` inside `G[P]` such that every `x ∈ P`
has at least `2 * k - 1` neighbors inside `P`, then `¬ GraphBound G k`. -/
theorem not_graphBound_of_triangle_pad_matching [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (b : Fin 3 → α) (hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)))
    (hb_deg : ∀ r : Fin 3, 2 * k ≤ G.degree (b r))
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hp_deg : ∀ x, (∀ r, x ≠ b r) →
      2 * k - 1 ≤ ((G.neighborFinset x).filter fun y ↦ ∀ r, y ≠ b r).card) :
    ¬ GraphBound G k := by
  classical
  have hb_inj : Function.Injective b := by
    intro r s hrs
    by_contra hne
    have hcases : s = r + 1 ∨ r = s + 1 := by
      clear hb_adj hb_deg b hrs mate hm_pad hm_inv hm_adj hp_deg hk; revert r s hne; decide
    rcases hcases with rfl | rfl
    · exact G.ne_of_adj (hb_adj r) hrs
    · exact G.ne_of_adj (hb_adj s) hrs.symm
  have hb_adj2 : ∀ r : Fin 3, G.Adj (b r) (b (r + 2)) := fun r ↦ by
    have := (hb_adj (r + 2)).symm
    rwa [fin3_add2_add1_bo] at this
  let isPad : α → Prop := fun x ↦ ∀ r : Fin 3, x ≠ b r
  let H : SimpleGraph α :=
    { Adj := fun x y ↦ isPad x ∧ isPad y ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  have hH_deg : ∀ x, isPad x → 2 * (k - 1) ≤ H.degree x := by
    intro x hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset x =
        ((G.neighborFinset x).filter fun y ↦ isPad y).erase (mate x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, H]
      constructor
      · rintro ⟨_, hy, hadj, hnm⟩; exact ⟨hnm, hadj, hy⟩
      · rintro ⟨hnm, hadj, hy⟩; exact ⟨hx, hy, hadj, hnm⟩
    have hmem : mate x ∈ (G.neighborFinset x).filter fun y ↦ isPad y :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr (hm_adj x hx),
        hm_pad x hx⟩
    rw [hset, Finset.card_erase_of_mem hmem]
    have hge : 2 * k - 1 ≤ ((G.neighborFinset x).filter fun y ↦ isPad y).card := hp_deg x hx
    omega
  obtain ⟨dir, hdir_adj, hdir_asym, _, hdir_out⟩ := exists_balanced_orientation H
  have hrank_ex : ∀ u : α, ∃ r : α → ℕ,
      (∀ w, G.Adj u w → 1 ≤ r w ∧ r w ≤ G.degree u) ∧
      (∀ w, ¬ G.Adj u w → r w = G.degree u + 1) ∧
      (∀ w₁ w₂, G.Adj u w₁ → G.Adj u w₂ → r w₁ = r w₂ → w₁ = w₂) ∧
      (∀ q : Fin 3, u = b q →
        r (b (q + 1)) = 1 ∧ r (b (q + 2)) = k + 1) ∧
      (isPad u →
        r (mate u) = 1 ∧
        ∀ w, G.Adj u w → w ≠ mate u → r w ≤ k → dir u w = true) := by
    intro u
    by_cases hpu : isPad u
    · let outs : Finset α := Finset.univ.filter fun w ↦ dir u w = true
      have houts_card : k - 1 ≤ outs.card := by
        have h1 : H.degree u / 2 ≤ outs.card := hdir_out u
        have h2 := hH_deg u hpu
        omega
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq houts_card
      let N := G.neighborFinset u
      let B₁ : Finset α := {mate u}
      let B₃ : Finset α := ∅
      have hB₁_sub : B₁ ⊆ N := by
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G u _).mpr (hm_adj u hpu)
      have hB₂_subN : B₂ ⊆ N := by
        intro w hw
        have hd : dir u w = true := (Finset.mem_filter.mp (hB₂_sub hw)).2
        exact (SimpleGraph.mem_neighborFinset G u w).mpr (hdir_adj u w hd).2.2.1
      have h12 : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_singleton.mp hw1] at hw2
        have hd : dir u (mate u) = true := (Finset.mem_filter.mp (hB₂_sub hw2)).2
        exact (hdir_adj u (mate u) hd).2.2.2 rfl
      let B₄ : Finset α := N \ (B₁ ∪ B₂)
      have hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ = N := by
        simp only [B₃, B₄, Finset.union_empty]
        exact Finset.union_sdiff_of_subset (Finset.union_subset hB₁_sub hB₂_subN)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, _, hb4⟩ :=
        exists_fourBlock_ranking h12 (Finset.disjoint_empty_right B₁)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
          (Finset.disjoint_empty_right B₂)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)
          (Finset.disjoint_empty_left B₄) hun
      have hNcard : N.card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := u)
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G u w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G u w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G u w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G u w₂).mpr h2) heq
      · intro q hq; exact absurd hq (hpu q)
      · intro _
        refine ⟨?_, ?_⟩
        · have := hb1 (mate u) (Finset.mem_singleton_self _)
          simp only [B₁, Finset.card_singleton] at this; omega
        · intro w hadj hne hle
          have hwN : w ∈ N := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
          by_cases hwB₂ : w ∈ B₂
          · exact (Finset.mem_filter.mp (hB₂_sub hwB₂)).2
          · exfalso
            have hwB₄ : w ∈ B₄ := by
              simp only [B₄, Finset.mem_sdiff, Finset.mem_union, B₁, Finset.mem_singleton]
              exact ⟨hwN, fun h ↦ h.elim hne hwB₂⟩
            have := hb4 w hwB₄
            simp only [B₁, Finset.card_singleton, hB₂_card, Finset.card_empty] at this
            omega
    · have hexq : ∃ q₀ : Fin 3, u = b q₀ := by
        by_contra hno; push_neg at hno; exact hpu hno
      obtain ⟨q₀, rfl⟩ := hexq
      let N := G.neighborFinset (b q₀)
      let B₁ : Finset α := {b (q₀ + 1)}
      let B₃ : Finset α := {b (q₀ + 2)}
      let rem : Finset α := (N.erase (b (q₀ + 1))).erase (b (q₀ + 2))
      have hrem_card : k - 1 ≤ rem.card := by
        have h1 : N.card = G.degree (b q₀) := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b q₀)
        have hm1 : b (q₀ + 1) ∈ N := (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj q₀)
        have hm2 : b (q₀ + 2) ∈ N.erase (b (q₀ + 1)) :=
          Finset.mem_erase.mpr ⟨fun h ↦ fin3_add1_ne_add2_bo q₀ (hb_inj h).symm,
            (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj2 q₀)⟩
        have hc2 : rem.card + 1 = (N.erase (b (q₀ + 1))).card := Finset.card_erase_add_one hm2
        have hc1 : (N.erase (b (q₀ + 1))).card + 1 = N.card := Finset.card_erase_add_one hm1
        have hdeg := hb_deg q₀
        omega
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq hrem_card
      have hB₁_sub : B₁ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj q₀)
      have hB₃_sub : B₃ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj2 q₀)
      have hB₂_subN : B₂ ⊆ N := fun w hw ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB₂_sub hw))
      have h12 : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_singleton.mp hw1] at hw2
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hB₂_sub hw2))).1 rfl
      have h13 : Disjoint B₁ B₃ := by
        rw [Finset.disjoint_singleton]
        exact fun h ↦ fin3_add1_ne_add2_bo q₀ (hb_inj h)
      have h23 : Disjoint B₂ B₃ := by
        rw [Finset.disjoint_right]
        intro w hw3 hw2
        rw [Finset.mem_singleton.mp hw3] at hw2
        exact (Finset.mem_erase.mp (hB₂_sub hw2)).1 rfl
      let B₄ : Finset α := N \ (B₁ ∪ B₂ ∪ B₃)
      have hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ = N :=
        Finset.union_sdiff_of_subset
          (Finset.union_subset (Finset.union_subset hB₁_sub hB₂_subN) hB₃_sub)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, hb3, _⟩ :=
        exists_fourBlock_ranking h12 h13
          (Finset.disjoint_sdiff.mono_left (Finset.subset_union_left.trans Finset.subset_union_left))
          h23
          (Finset.disjoint_sdiff.mono_left (Finset.subset_union_right.trans Finset.subset_union_left))
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_right) hun
      have hNcard : N.card = G.degree (b q₀) := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b q₀)
      refine ⟨r, ?_, ?_, ?_, ?_, fun h ↦ absurd rfl (h q₀)⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G _ w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G _ w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G _ w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G _ w₂).mpr h2) heq
      · intro q hq
        have hqq : q₀ = q := hb_inj hq
        subst hqq
        have h1 := hb1 (b (q₀ + 1)) (Finset.mem_singleton_self _)
        have h3 := hb3 (b (q₀ + 2)) (Finset.mem_singleton_self _)
        simp only [B₁, B₃, Finset.card_singleton, hB₂_card] at h1 h3
        omega
  choose rk hrk_mem hrk_nmem hrk_inj hrk_party hrk_pad using hrank_ex
  let p : GraphProfile G :=
    { rank := rk
      rank_pos := fun i j h ↦ (hrk_mem i j h).1
      rank_le := fun i j h ↦ (hrk_mem i j h).2
      rank_inj := fun i j₁ j₂ h1 h2 heq ↦ hrk_inj i j₁ j₂ h1 h2 heq
      rank_self := fun i ↦ hrk_nmem i i (G.loopless i) }
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb p
  refine not_isKStable_of_party G p.rank k b hb_inj isPad mate hb_adj ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ hμ
  · intro r
    obtain ⟨h1, h2⟩ := hrk_party (b r) r rfl
    change rk (b r) (b (r + 1)) + k ≤ rk (b r) (b (r + 2))
    omega
  · intro r
    obtain ⟨_, h2⟩ := hrk_party (b r) r rfl
    have hself : rk (b r) (b r) = G.degree (b r) + 1 := hrk_nmem (b r) (b r) (G.loopless _)
    have hdeg := hb_deg r
    change rk (b r) (b (r + 2)) + k ≤ rk (b r) (b r)
    omega
  · intro r y _
    by_cases hpy : isPad y
    · exact Or.inr hpy
    · left; by_contra hno; push_neg at hno; exact hpy (fun s h ↦ hno s h)
  · intro x r hx; exact hx r
  · intro x hx
    exact ⟨hm_pad x hx, hm_inv x hx, hm_adj x hx, (hrk_pad x hx).1⟩
  · intro x hx
    have hself : rk x x = G.degree x + 1 := hrk_nmem x x (G.loopless x)
    have hdeg_ge : 2 * k - 1 ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (hp_deg x hx).trans (Finset.card_le_card (Finset.filter_subset _ _))
    change k < rk x x
    omega
  · intro x y hx hadj hne hle
    have hdir_xy : dir x y = true := (hrk_pad x hx).2 y hadj hne hle
    have hy : isPad y := (hdir_adj x y hdir_xy).2.1
    refine ⟨hy, ?_⟩
    by_contra hnot
    have hle_yx : rk y x ≤ k := Nat.le_of_not_lt hnot
    have hne_yx : x ≠ mate y := fun h ↦ hne (by rw [h, hm_inv y hy])
    have hdir_yx : dir y x = true := (hrk_pad y hy).2 x hadj.symm hne_yx hle_yx
    have hfalse := hdir_asym x y hdir_xy
    rw [hdir_yx] at hfalse
    exact Bool.noConfusion hfalse

/-- Threshold form of `not_graphBound_of_triangle_pad_matching`. -/
theorem graphThreshold_ge_of_triangle_pad_matching [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (b : Fin 3 → α) (hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)))
    (hb_deg : ∀ r : Fin 3, 2 * k ≤ G.degree (b r))
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hp_deg : ∀ x, (∀ r, x ≠ b r) →
      2 * k - 1 ≤ ((G.neighborFinset x).filter fun y ↦ ∀ r, y ≠ b r).card) :
    k + 1 ≤ graphThreshold G := by
  by_contra hlt
  have hle : graphThreshold G ≤ k := by omega
  exact not_graphBound_of_triangle_pad_matching hk b hb_adj hb_deg mate hm_pad hm_inv hm_adj
    hp_deg ((graphThreshold_spec G).2.of_le hle)
/-! ### Part 3: Universal dense minimum-degree lower bounds (Theorem 42a–42c) -/

/-- **Theorem 42a (universal dense odd-order minimum-degree lower bound).**
For every finite simple graph `G` on odd order `n = |V|` with minimum degree `d` satisfying
`n + 3 ≤ 2 * d`, `d / 2 ≤ graphThreshold G`. This generalizes Y. Chen's complete-graph lower
bound (`K(K_n) ≥ (n - 1) / 2` for odd `n ≥ 5`) to all dense graphs with `δ(G) ≥ (n + 3) / 2`. -/
theorem graphThreshold_ge_of_odd_minDeg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {d : ℕ}
    (hodd : ¬ 2 ∣ Fintype.card α)
    (hd_card : Fintype.card α + 3 ≤ 2 * d)
    (hmin : ∀ v, d ≤ G.degree v) :
    d / 2 ≤ graphThreshold G := by
  classical
  have hne_α : Nonempty α := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : Fintype.card α = 0 := Fintype.card_eq_zero
    exact hodd ⟨0, by omega⟩
  obtain ⟨u₀⟩ := hne_α
  have hdeg_lt : ∀ v : α, G.degree v < Fintype.card α := fun v ↦ G.degree_lt_card_verts v
  have hn5 : 5 ≤ Fintype.card α := by
    have := hmin u₀; have := hdeg_lt u₀; omega
  have hd4 : 4 ≤ d := by omega
  have hu₀_pos : 0 < (G.neighborFinset u₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin u₀; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hu₀_pos
  have huv : G.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset G u₀ v₀).mp hv₀
  have hcommon : ((G.neighborFinset u₀) ∩ (G.neighborFinset v₀)).Nonempty := by
    have hcard_un : ((G.neighborFinset u₀) ∪ (G.neighborFinset v₀)).card ≤ Fintype.card α :=
      Finset.card_le_univ _
    have hcard_add := Finset.card_union_add_card_inter (G.neighborFinset u₀) (G.neighborFinset v₀)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard_add
    have hu := hmin u₀; have hv := hmin v₀
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hcommon
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw₀
  rcases hw₀ with ⟨huw, hvw⟩
  let b : Fin 3 → α := fun r ↦ match r with
    | ⟨0, _⟩ => u₀
    | ⟨1, _⟩ => v₀
    | ⟨2, _⟩ => w₀
  have hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)) := by
    rintro ⟨r, hr⟩
    match r with
    | 0 => exact huv
    | 1 => exact hvw
    | 2 => exact huw.symm
  let P : Finset α := Finset.univ.filter fun y ↦ ∀ r : Fin 3, y ≠ b r
  have hP_card : P.card + 3 = Fintype.card α := by
    have hB_card : ({u₀, v₀, w₀} : Finset α).card = 3 := by
      have h1 : u₀ ≠ v₀ := G.ne_of_adj huv
      have h2 : u₀ ≠ w₀ := G.ne_of_adj huw
      have h3 : v₀ ≠ w₀ := G.ne_of_adj hvw
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    have hP_eq : P = Finset.univ \ ({u₀, v₀, w₀} : Finset α) := by
      ext y
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rintro (rfl | rfl | rfl)
        · exact h 0 rfl
        · exact h 1 rfl
        · exact h 2 rfl
      · intro h ⟨r, hr⟩
        match r with
        | 0 => intro hy; exact h (Or.inl hy)
        | 1 => intro hy; exact h (Or.inr (Or.inl hy))
        | 2 => intro hy; exact h (Or.inr (Or.inr hy))
    rw [hP_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB_card]
    omega
  have hP_even : 2 ∣ P.card := by
    rcases Nat.even_or_odd (Fintype.card α) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd ⟨m, by omega⟩ hodd
    · exact ⟨m - 1, by omega⟩
  have hP_deg : ∀ x ∈ P, d - 3 ≤ (P.filter (G.Adj x)).card := by
    intro x _
    have hsub : (G.neighborFinset x) \ ({u₀, v₀, w₀} : Finset α) ⊆ P.filter (G.Adj x) := by
      intro y hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton] at hy
      refine Finset.mem_filter.mpr ⟨?_, hy.1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, hr⟩
      match r with
      | 0 => intro h; exact hy.2 (Or.inl h)
      | 1 => intro h; exact hy.2 (Or.inr (Or.inl h))
      | 2 => intro h; exact hy.2 (Or.inr (Or.inr h))
    have hcard_le := Finset.card_le_card hsub
    have hdiff := Finset.le_card_sdiff ({u₀, v₀, w₀} : Finset α) (G.neighborFinset x)
    have h3 : ({u₀, v₀, w₀} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hdiff
    have hx := hmin x
    omega
  obtain ⟨ν, hν_acc, hν_supp⟩ := exists_pm_of_minDeg_half (G := G) hP_even
    (fun u hu ↦ by have := hP_deg u hu; omega)
  let k : ℕ := (d - 2) / 2
  have hk1 : 1 ≤ k := by omega
  have hge := graphThreshold_ge_of_triangle_pad_matching (G := G) hk1 b hb_adj
    (fun r ↦ by have := hmin (b r); omega)
    ν.val
    (fun x hx r ↦ by
      have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hne : ν.val x ≠ x := (hν_supp x).mpr hxP
      have hne' : ν.val (ν.val x) ≠ ν.val x := by rw [ν.2 x]; exact hne.symm
      exact (Finset.mem_filter.mp ((hν_supp (ν.val x)).mp hne')).2 r)
    (fun x _ ↦ ν.2 x)
    (fun x hx ↦ by
      have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact (hν_acc x).resolve_left ((hν_supp x).mpr hxP))
    (fun x hx ↦ by
      have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have h1 := hP_deg x hxP
      have heq : ((G.neighborFinset x).filter fun y ↦ ∀ r, y ≠ b r) = P.filter (G.Adj x) := by
        ext y
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, P, Finset.mem_univ, true_and]
        exact and_comm
      rw [heq]; omega)
  have harith : k + 1 = d / 2 := by omega
  rwa [harith] at hge

/-- **Theorem 42b (universal dense even-order minimum-degree lower bound).**
For every nonempty finite simple graph `G` on even order `n = |V|` with minimum degree `d`
satisfying `n + 4 ≤ 2 * d`, `(d - 1) / 2 ≤ graphThreshold G`. -/
theorem graphThreshold_ge_of_even_minDeg [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {d : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hd_card : Fintype.card α + 4 ≤ 2 * d)
    (hmin : ∀ v, d ≤ G.degree v) :
    (d - 1) / 2 ≤ graphThreshold G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty α›
  let β := {v : α // v ≠ v₀}
  let H : SimpleGraph β := G.induce {v : α | v ≠ v₀}
  have hcardβ : Fintype.card β + 1 = Fintype.card α := by
    have h1 : Fintype.card β = (Finset.univ.erase v₀).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    omega
  have hoddβ : ¬ 2 ∣ Fintype.card β := by
    rcases heven with ⟨m, hm⟩
    rintro ⟨q, hq⟩
    omega
  have hdegβ : ∀ u : β, d - 1 ≤ H.degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_eq : (H.neighborFinset u).card = ((G.neighborFinset u.1).erase v₀).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset G u.1 w.1).mpr hw⟩
      · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
        exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H u _).mpr hy.2, rfl⟩
    rw [hcard_eq]
    have hle := Finset.card_erase_le (s := G.neighborFinset u.1) (a := v₀)
    have h1 : (G.neighborFinset u.1).card - 1 ≤ ((G.neighborFinset u.1).erase v₀).card := by
      by_cases hv : v₀ ∈ G.neighborFinset u.1
      · rw [Finset.card_erase_of_mem hv]
      · rw [Finset.erase_eq_of_notMem hv]; omega
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hu := hmin u.1
    omega
  have hlow := graphThreshold_ge_of_odd_minDeg (G := H) (d := d - 1) hoddβ (by omega) hdegβ
  have hmono : graphThreshold H ≤ graphThreshold G :=
    graphThreshold_le (graphThreshold_spec G).1
      ((graphThreshold_spec G).2.of_injective Subtype.val Subtype.val_injective fun _ _ h ↦ h)
  exact hlow.trans hmono

/-- **Theorem 42c (dense regular graph threshold sandwich; width ≤ 1, or 2 when |V| and d are both even).**
For every nonempty `d`-regular graph `G` on `n = |V|` vertices:
- if `n` is odd and `n + 3 ≤ 2 * d`, then `d / 2 ≤ K(G) ≤ (d + 2) / 2`;
- if `n` is even and `n + 4 ≤ 2 * d`, then `(d - 1) / 2 ≤ K(G) ≤ (d + 2) / 2`. -/
theorem graphThreshold_regular_dense_sandwich [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v, G.degree v = d) :
    ((¬ 2 ∣ Fintype.card α) → Fintype.card α + 3 ≤ 2 * d →
      d / 2 ≤ graphThreshold G ∧ graphThreshold G ≤ (d + 2) / 2) ∧
    ((2 ∣ Fintype.card α) → Fintype.card α + 4 ≤ 2 * d →
      (d - 1) / 2 ≤ graphThreshold G ∧ graphThreshold G ≤ (d + 2) / 2) := by
  have hup : graphThreshold G ≤ (d + 2) / 2 :=
    graphThreshold_le (by omega) fun p ↦
      exists_isKStable_of_rank_self_le G p.rank _ p.rank_pos fun i ↦ by
        have h1 := p.rank_self i; have h2 := hreg i; omega
  exact ⟨fun hodd hd ↦ ⟨graphThreshold_ge_of_odd_minDeg hodd hd (fun v ↦ (hreg v).ge), hup⟩,
    fun heven hd ↦ ⟨graphThreshold_ge_of_even_minDeg heven hd (fun v ↦ (hreg v).ge), hup⟩⟩
/-! ### Part 4: Greedy multipartite perfect matching and odd-order multipartite lower bound -/

omit [Fintype α] in
/-- Greedy perfect matching in any even-sized colored finset where no color class exceeds half the
total size. -/
private lemma exists_multipartite_pm [DecidableEq α] {r : ℕ} (col : α → Fin r)
    (S : Finset α) (heven : 2 ∣ S.card)
    (hbal : ∀ c : Fin r, 2 * (S.filter fun x ↦ col x = c).card ≤ S.card) :
    ∃ mate : α → α,
      (∀ x ∈ S, mate x ∈ S) ∧
      (∀ x ∈ S, mate (mate x) = x) ∧
      (∀ x ∈ S, col x ≠ col (mate x)) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp hn
      refine ⟨id, fun x hx ↦ by rw [hSe] at hx; exact absurd hx (Finset.notMem_empty x),
        fun _ _ ↦ rfl, fun x hx ↦ by rw [hSe] at hx; exact absurd hx (Finset.notMem_empty x)⟩
    · have hn2 : 2 ≤ n := by rcases heven with ⟨q, hq⟩; omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hS_ne
      have hr_pos : 0 < r := (col x₀).pos
      letI : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
      let cnt : Fin r → ℕ := fun c ↦ (S.filter fun x ↦ col x = c).card
      obtain ⟨c₁, _, hc₁_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) cnt
        Finset.univ_nonempty
      have hc₁_pos : 0 < cnt c₁ := by
        have hle : cnt (col x₀) ≤ cnt c₁ := hc₁_max (col x₀) (Finset.mem_univ _)
        have hpos : 0 < cnt (col x₀) :=
          Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hc₁_pos
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxS, hxcol⟩
      have hother : (S.filter fun y ↦ col y ≠ c₁).Nonempty := by
        have hsplit : (S.filter fun y ↦ col y = c₁).card + (S.filter fun y ↦ col y ≠ c₁).card = S.card :=
          Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun y ↦ col y = c₁)
        have hle : 2 * (S.filter fun y ↦ col y = c₁).card ≤ S.card := hbal c₁
        exact Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hother
      rw [Finset.mem_filter] at hy
      rcases hy with ⟨hyS, hycol⟩
      have hxy : x ≠ y := fun h ↦ hycol (h ▸ hxcol)
      let S' : Finset α := (S.erase x).erase y
      have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
      have hS'_card : S'.card = n - 2 := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hy_er
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hxS
        omega
      have hS'_even : 2 ∣ S'.card := by rcases heven with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      have hS'_bal : ∀ c : Fin r, 2 * (S'.filter fun z ↦ col z = c).card ≤ S'.card := by
        intro c
        by_cases hc1 : c = c₁
        · subst hc1
          have hsub : S'.filter (fun z ↦ col z = c) ⊆ (S.filter fun z ↦ col z = c).erase x := by
            intro z hz
            rw [Finset.mem_filter] at hz
            rw [Finset.mem_erase, Finset.mem_filter]
            have hz1 := Finset.mem_erase.mp hz.1
            have hz2 := Finset.mem_erase.mp hz1.2
            exact ⟨hz2.1, hz2.2, hz.2⟩
          have hx_in : x ∈ S.filter fun z ↦ col z = c := Finset.mem_filter.mpr ⟨hxS, hxcol⟩
          have hle := Finset.card_le_card hsub
          have her := Finset.card_erase_add_one hx_in
          have hb := hbal c
          omega
        · by_cases hcy : c = col y
          · subst hcy
            have hsub : S'.filter (fun z ↦ col z = col y) ⊆
                (S.filter fun z ↦ col z = col y).erase y := by
              intro z hz
              rw [Finset.mem_filter] at hz
              rw [Finset.mem_erase, Finset.mem_filter]
              have hz1 := Finset.mem_erase.mp hz.1
              have hz2 := Finset.mem_erase.mp hz1.2
              exact ⟨hz1.1, hz2.2, hz.2⟩
            have hy_in : y ∈ S.filter fun z ↦ col z = col y := Finset.mem_filter.mpr ⟨hyS, rfl⟩
            have hle := Finset.card_le_card hsub
            have her := Finset.card_erase_add_one hy_in
            have hb := hbal (col y)
            omega
          · have hsub : S'.filter (fun z ↦ col z = c) ⊆ S.filter fun z ↦ col z = c :=
              Finset.filter_subset_filter _
                ((Finset.erase_subset y _).trans (Finset.erase_subset x S))
            have hle := Finset.card_le_card hsub
            have hlt : 2 * (S.filter fun z ↦ col z = c).card < S.card := by
              have hbc : 2 * (S.filter fun z ↦ col z = c).card ≤ S.card := hbal c
              by_contra hnot
              have heq : 2 * (S.filter fun z ↦ col z = c).card = S.card := by omega
              have hmax : (S.filter fun z ↦ col z = c).card ≤ (S.filter fun z ↦ col z = c₁).card :=
                hc₁_max c (Finset.mem_univ c)
              have hdisj : Disjoint (S.filter fun z ↦ col z = c₁) (S.filter fun z ↦ col z = c) := by
                rw [Finset.disjoint_left]
                intro z hz1 hz2
                exact hc1 ((Finset.mem_filter.mp hz2).2.symm.trans (Finset.mem_filter.mp hz1).2)
              have hun_sub :
                  (S.filter fun z ↦ col z = c₁) ∪ (S.filter fun z ↦ col z = c) ⊆ S :=
                Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              have hcard_un :
                  ((S.filter fun z ↦ col z = c₁) ∪ (S.filter fun z ↦ col z = c)).card = S.card := by
                have h1 := Finset.card_union_of_disjoint hdisj
                have h2 := Finset.card_le_card hun_sub
                omega
              have hun_eq :
                  (S.filter fun z ↦ col z = c₁) ∪ (S.filter fun z ↦ col z = c) = S :=
                Finset.eq_of_subset_of_card_le hun_sub (by omega)
              have hy_in : y ∈ (S.filter fun z ↦ col z = c₁) ∪ (S.filter fun z ↦ col z = c) := by
                rwa [hun_eq]
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hy_in
              rcases hy_in with ⟨_, h1⟩ | ⟨_, h2⟩
              · exact hycol h1
              · exact hcy h2.symm
            rcases heven with ⟨q, hq⟩
            omega
      obtain ⟨m', hm'_mem, hm'_inv, hm'_col⟩ := ih S'.card (by omega) S' hS'_even hS'_bal rfl
      let mate : α → α := fun z ↦ if z = x then y else if z = y then x else m' z
      have hnotx : ∀ z ∈ S', m' z ≠ x := fun z hz h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hm'_mem z hz)).2).1 h
      have hnoty : ∀ z ∈ S', m' z ≠ y := fun z hz h ↦
        (Finset.mem_erase.mp (hm'_mem z hz)).1 h
      refine ⟨mate, ?_, ?_, ?_⟩
      · intro z hz
        by_cases hzx : z = x
        · simp only [mate, if_pos hzx]; exact hyS
        · by_cases hzy : z = y
          · simp only [mate, if_neg hzx, if_pos hzy]; exact hxS
          · simp only [mate, if_neg hzx, if_neg hzy]
            have hz' : z ∈ S' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hm'_mem z hz'))
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [mate, hxy.symm]
        · by_cases hzy : z = y
          · subst hzy; simp [mate]
          · have hz' : z ∈ S' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
            simp only [mate, if_neg hzx, if_neg hzy, if_neg (hnotx z hz'), if_neg (hnoty z hz')]
            exact hm'_inv z hz'
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp only [mate, if_pos rfl]; rw [hxcol]; exact Ne.symm hycol
        · by_cases hzy : z = y
          · subst hzy; simp only [mate, if_neg hxy.symm, ↓reduceIte]; rw [hxcol]; exact hycol
          · have hz' : z ∈ S' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
            simp only [mate, if_neg hzx, if_neg hzy]
            exact hm'_col z hz'

private lemma completeMultipartite_card_part {r : ℕ} (a : Fin r → ℕ) (i₀ : Fin r) :
    (Finset.univ.filter fun v : (i : Fin r) × Fin (a i) ↦ v.1 = i₀).card = a i₀ := by
  have heq : (Finset.univ.filter fun v : (i : Fin r) × Fin (a i) ↦ v.1 = i₀) =
      (Finset.univ : Finset (Fin (a i₀))).image (fun x ↦ ⟨i₀, x⟩) := by
    ext ⟨i, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; subst hi; exact ⟨x, rfl⟩
    · rintro ⟨y, h⟩; exact (Sigma.mk.inj h).1.symm
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y h; exact eq_of_heq (Sigma.mk.inj h).2

private lemma completeMultipartite_degree {r : ℕ} (a : Fin r → ℕ)
    (v : (i : Fin r) × Fin (a i)) :
    (completeMultipartite a).degree v = (∑ i : Fin r, a i) - a v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (Finset.univ.filter fun w : (i : Fin r) × Fin (a i) ↦ w.1 = v.1).card +
      (Finset.univ.filter fun w : (i : Fin r) × Fin (a i) ↦ w.1 ≠ v.1).card =
      Fintype.card ((i : Fin r) × Fin (a i)) := by
    have := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset ((i : Fin r) × Fin (a i)))) (p := fun w ↦ w.1 = v.1)
    simpa [Finset.card_univ] using this
  have hnb : (completeMultipartite a).neighborFinset v =
      Finset.univ.filter fun w : (i : Fin r) × Fin (a i) ↦ w.1 ≠ v.1 := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, completeMultipartite, ne_comm]
  rw [hnb]
  have htot : Fintype.card ((i : Fin r) × Fin (a i)) = ∑ i : Fin r, a i := by
    simp [Fintype.card_sigma]
  rw [htot, completeMultipartite_card_part] at hpart
  omega

/-- General odd-order complete multipartite lower bound from a triangle on parts `(i₀, i₁, i₂)`
and balanced orientation + greedy perfect matching on the complement. -/
theorem graphThreshold_completeMultipartite_ge_odd {r : ℕ} (a : Fin r → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (i₀ i₁ i₂ : Fin r) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (ha0 : 1 ≤ a i₀) (ha1 : 1 ≤ a i₁) (ha2 : 1 ≤ a i₂)
    (hodd : ¬ 2 ∣ ∑ i : Fin r, a i)
    (hbal : ∀ i : Fin r,
      2 * (if i = i₀ ∨ i = i₁ ∨ i = i₂ then a i - 1 else a i) ≤ (∑ j : Fin r, a j) - 3)
    (hdeg_tri : ∀ i : Fin r, i = i₀ ∨ i = i₁ ∨ i = i₂ →
      2 * k ≤ (∑ j : Fin r, a j) - a i)
    (hdeg_pad : ∀ i : Fin r,
      2 * k - 1 ≤ (∑ j : Fin r, a j) - 3 -
        (if i = i₀ ∨ i = i₁ ∨ i = i₂ then a i - 1 else a i)) :
    k + 1 ≤ graphThreshold (completeMultipartite a) := by
  classical
  let V := (i : Fin r) × Fin (a i)
  let G := completeMultipartite a
  let v₀ : V := ⟨i₀, ⟨0, ha0⟩⟩
  let v₁ : V := ⟨i₁, ⟨0, ha1⟩⟩
  let v₂ : V := ⟨i₂, ⟨0, ha2⟩⟩
  let b : Fin 3 → V := fun q ↦ match q with
    | ⟨0, _⟩ => v₀
    | ⟨1, _⟩ => v₁
    | ⟨2, _⟩ => v₂
  have hb_adj : ∀ q : Fin 3, G.Adj (b q) (b (q + 1)) := by
    rintro ⟨q, hq⟩
    match q with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h02.symm
  let P : Finset V := Finset.univ.filter fun x ↦ ∀ q : Fin 3, x ≠ b q
  have hN : Fintype.card V = ∑ i : Fin r, a i := by simp [V, Fintype.card_sigma]
  have hB3 : ({v₀, v₁, v₂} : Finset V).card = 3 := by
    have hne01 : v₀ ≠ v₁ := fun h ↦ h01 (Sigma.mk.inj h).1
    have hne02 : v₀ ≠ v₂ := fun h ↦ h02 (Sigma.mk.inj h).1
    have hne12 : v₁ ≠ v₂ := fun h ↦ h12 (Sigma.mk.inj h).1
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hP_eq : P = Finset.univ \ ({v₀, v₁, v₂} : Finset V) := by
    ext x
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rintro (rfl | rfl | rfl)
      · exact h 0 rfl
      · exact h 1 rfl
      · exact h 2 rfl
    · intro h ⟨q, hq⟩
      match q with
      | 0 => intro hx; exact h (Or.inl hx)
      | 1 => intro hx; exact h (Or.inr (Or.inl hx))
      | 2 => intro hx; exact h (Or.inr (Or.inr hx))
  have hP_card : P.card = (∑ i : Fin r, a i) - 3 := by
    rw [hP_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hB3]
  have hsum_ge3 : 3 ≤ ∑ i : Fin r, a i := by
    have hle : ({v₀, v₁, v₂} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hP_even : 2 ∣ P.card := by
    rcases Nat.even_or_odd (∑ i : Fin r, a i) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd ⟨m, by omega⟩ hodd
    · exact ⟨m - 1, by omega⟩
  have hP_part : ∀ i : Fin r,
      (P.filter fun x ↦ x.1 = i).card =
        if i = i₀ ∨ i = i₁ ∨ i = i₂ then a i - 1 else a i := by
    intro i
    let S_i : Finset V := Finset.univ.filter fun x ↦ x.1 = i
    have hSi_card : S_i.card = a i := completeMultipartite_card_part a i
    by_cases hi : i = i₀ ∨ i = i₁ ∨ i = i₂
    · rw [if_pos hi]
      rcases hi with hi0 | hi1 | hi2
      · subst hi0
        have hfilt : P.filter (fun x ↦ x.1 = i) = S_i.erase v₀ := by
          ext x
          simp only [Finset.mem_filter, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, S_i]
          constructor
          · rintro ⟨hnot, hxi⟩
            exact ⟨fun h ↦ hnot (Or.inl h), hxi⟩
          · rintro ⟨hne, hxi⟩
            refine ⟨?_, hxi⟩
            rintro (rfl | rfl | rfl)
            · exact hne rfl
            · exact h01.symm hxi
            · exact h02.symm hxi
        rw [hfilt, Finset.card_erase_of_mem (show v₀ ∈ S_i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), hSi_card]
      · subst hi1
        have hfilt : P.filter (fun x ↦ x.1 = i) = S_i.erase v₁ := by
          ext x
          simp only [Finset.mem_filter, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, S_i]
          constructor
          · rintro ⟨hnot, hxi⟩
            exact ⟨fun h ↦ hnot (Or.inr (Or.inl h)), hxi⟩
          · rintro ⟨hne, hxi⟩
            refine ⟨?_, hxi⟩
            rintro (rfl | rfl | rfl)
            · exact h01 hxi
            · exact hne rfl
            · exact h12.symm hxi
        rw [hfilt, Finset.card_erase_of_mem (show v₁ ∈ S_i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), hSi_card]
      · subst hi2
        have hfilt : P.filter (fun x ↦ x.1 = i) = S_i.erase v₂ := by
          ext x
          simp only [Finset.mem_filter, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, S_i]
          constructor
          · rintro ⟨hnot, hxi⟩
            exact ⟨fun h ↦ hnot (Or.inr (Or.inr h)), hxi⟩
          · rintro ⟨hne, hxi⟩
            refine ⟨?_, hxi⟩
            rintro (rfl | rfl | rfl)
            · exact h02 hxi
            · exact h12 hxi
            · exact hne rfl
        rw [hfilt, Finset.card_erase_of_mem (show v₂ ∈ S_i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), hSi_card]
    · rw [if_neg hi]
      have hfilt : P.filter (fun x ↦ x.1 = i) = S_i := by
        ext x
        simp only [Finset.mem_filter, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, S_i]
        constructor
        · exact fun ⟨_, h⟩ ↦ h
        · intro hxi
          refine ⟨?_, hxi⟩
          rintro (rfl | rfl | rfl)
          · exact hi (Or.inl hxi.symm)
          · exact hi (Or.inr (Or.inl hxi.symm))
          · exact hi (Or.inr (Or.inr hxi.symm))
      rw [hfilt, hSi_card]
  obtain ⟨mate, hm_mem, hm_inv, hm_col⟩ :=
    exists_multipartite_pm (fun x : V ↦ x.1) P hP_even (fun i ↦ by
      rw [hP_part i, hP_card]; exact hbal i)
  refine graphThreshold_ge_of_triangle_pad_matching (G := G) hk b hb_adj ?_ mate ?_ ?_ ?_ ?_
  · rintro ⟨q, hq⟩
    rw [completeMultipartite_degree]
    match q with
    | 0 => exact hdeg_tri i₀ (Or.inl rfl)
    | 1 => exact hdeg_tri i₁ (Or.inr (Or.inl rfl))
    | 2 => exact hdeg_tri i₂ (Or.inr (Or.inr rfl))
  · intro x hx
    exact (Finset.mem_filter.mp (hm_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))).2
  · intro x hx
    exact hm_inv x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro x hx
    exact hm_col x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro x hx
    have hset : ((G.neighborFinset x).filter fun y ↦ ∀ q, y ≠ b q) =
        P.filter fun y ↦ y.1 ≠ x.1 := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, P, Finset.mem_univ, true_and, G,
        completeMultipartite]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩⟩
    rw [hset]
    have hsplit : (P.filter fun y ↦ y.1 = x.1).card + (P.filter fun y ↦ y.1 ≠ x.1).card = P.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := P) (p := fun y ↦ y.1 = x.1)
    rw [hP_part x.1, hP_card] at hsplit
    have hpad := hdeg_pad x.1
    omega

/-! ### Part 5: Complete tripartite exact & universal sandwich theorems (Theorem 42d–42g) -/

private lemma completeTripartite_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a₁ | 1 => b₁ | _ => c₁)) ≤
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a₂ | 1 => b₂ | _ => c₂)) := by
  let p₁ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a₁ | 1 => b₁ | _ => c₁
  let p₂ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a₂ | 1 => b₂ | _ => c₂
  have hle : ∀ i : Fin 3, p₁ i ≤ p₂ i := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc
  let f : ((i : Fin 3) × Fin (p₁ i)) → ((i : Fin 3) × Fin (p₂ i)) :=
    fun v ↦ ⟨v.1, ⟨v.2.val, lt_of_lt_of_le v.2.isLt (hle v.1)⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hi : i = j := (Sigma.mk.inj h).1
    subst hi
    have hx : x.val = y.val := by
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      exact congrArg (Fin.val (n := p₂ i)) h2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hx))
  exact graphThreshold_le (graphThreshold_spec _).1
    ((graphThreshold_spec _).2.of_injective f hf_inj fun _ _ h ↦ h)

/-- **Theorem 42d (exact complete tripartite threshold for all odd `a + b` with `2 ∣ c ∨ b < c`).**
For every `1 ≤ a ≤ b ≤ c` such that `a + b` is odd and either `c` is even or `b < c`,
`graphThreshold (K_{a, b, c}) = (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_eq_of_odd_sum {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hodd_ab : ¬ 2 ∣ (a + b)) (hc_cond : 2 ∣ c ∨ b < c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) = (a + b + 2) / 2 := by
  have heven_case : ∀ c', b ≤ c' → 2 ∣ c' →
      graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => a | 1 => b | _ => c')) = (a + b + 2) / 2 := by
    intro c' hbc' hc'_even
    by_cases hlarge : a + b ≤ c'
    · exact graphThreshold_completeTripartite_eq_of_large_third ha (by omega) (by omega)
    · apply le_antisymm
      · exact graphThreshold_completeTripartite_le_sum a b c'
      · let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c'
        have hsum : ∑ i : Fin 3, parts i = a + b + c' := by
          rw [Fin.sum_univ_three]
        have hge := graphThreshold_completeMultipartite_ge_odd parts
          (k := (a + b - 1) / 2) (by omega) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
          (by decide) (by decide) (by decide) ha (show 1 ≤ parts 1 by change 1 ≤ b; omega)
          (show 1 ≤ parts 2 by change 1 ≤ c'; omega)
          (by rw [hsum]; rcases hc'_even with ⟨q, hq⟩; rintro ⟨m, hm⟩; exact hodd_ab ⟨m - q, by omega⟩)
          (by
            intro ⟨i, hi⟩
            rw [hsum]
            match i with
            | 0 => simp [parts]; omega
            | 1 => simp [parts]; omega
            | 2 => simp [parts]; omega)
          (by
            intro ⟨i, hi⟩ _
            rw [hsum]
            match i with
            | 0 => simp [parts]; omega
            | 1 => simp [parts]; omega
            | 2 => simp [parts]; omega)
          (by
            intro ⟨i, hi⟩
            rw [hsum]
            match i with
            | 0 => simp [parts]; omega
            | 1 => simp [parts]; omega
            | 2 => simp [parts]; omega)
        have harith : (a + b - 1) / 2 + 1 = (a + b + 2) / 2 := by omega
        rwa [harith] at hge
  rcases hc_cond with hc_even | hlt
  · exact heven_case c hbc hc_even
  · by_cases hc_even : 2 ∣ c
    · exact heven_case c hbc hc_even
    · apply le_antisymm
      · exact graphThreshold_completeTripartite_le_sum a b c
      · have hc1_even : 2 ∣ (c - 1) := by
          rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact absurd ⟨m, by omega⟩ hc_even
          · exact ⟨m, by omega⟩
        have hsub := completeTripartite_mono (a₁ := a) (b₁ := b) (c₁ := c - 1)
          (a₂ := a) (b₂ := b) (c₂ := c) le_rfl le_rfl (by omega)
        rw [heven_case (c - 1) (by omega) hc1_even] at hsub
        exact hsub

/-- **Theorem 42e (exact 2-parameter even-diagonal complete tripartite threshold).**
Resolves the entire 2-parameter even diagonal left open by Theorem 41: for every `1 ≤ r ≤ m`,
`graphThreshold (K_{2r, 2m, 2m}) = r + m`. -/
theorem graphThreshold_completeTripartite_even_diag_eq {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r | 1 => 2 * m | _ => 2 * m)) = r + m := by
  apply le_antisymm
  · exact graphThreshold_completeTripartite_even_diag_le (by omega)
  · have hsub := completeTripartite_mono (a₁ := 2 * r - 1) (b₁ := 2 * m) (c₁ := 2 * m)
      (a₂ := 2 * r) (b₂ := 2 * m) (c₂ := 2 * m) (by omega) le_rfl le_rfl
    have heq := graphThreshold_completeTripartite_eq_of_odd_sum
      (a := 2 * r - 1) (b := 2 * m) (c := 2 * m) (by omega) (by omega) le_rfl
      (by rintro ⟨q, hq⟩; omega) (Or.inl ⟨m, rfl⟩)
    rw [heq] at hsub
    have harith : (2 * r - 1 + 2 * m + 2) / 2 = r + m := by omega
    rwa [harith] at hsub

/-- **Theorem 42f (2-parameter parity-jump plateau on `K_{a, 2m, 2m}`).**
For every `1 ≤ r < m`,
`K(K_{2r - 1, 2m, 2m}) = r + m = K(K_{2r, 2m, 2m}) < r + m + 1 = K(K_{2r + 1, 2m, 2m})`. -/
theorem graphThreshold_completeTripartite_even_diag_jump {r m : ℕ} (hr : 1 ≤ r) (hrm : r < m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r - 1 | 1 => 2 * m | _ => 2 * m)) = r + m ∧
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r | 1 => 2 * m | _ => 2 * m)) = r + m ∧
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r + 1 | 1 => 2 * m | _ => 2 * m)) = r + m + 1 := by
  refine ⟨?_, graphThreshold_completeTripartite_even_diag_eq hr (by omega), ?_⟩
  · have heq := graphThreshold_completeTripartite_eq_of_odd_sum
      (a := 2 * r - 1) (b := 2 * m) (c := 2 * m) (by omega) (by omega) le_rfl
      (by rintro ⟨q, hq⟩; omega) (Or.inl ⟨m, rfl⟩)
    have harith : (2 * r - 1 + 2 * m + 2) / 2 = r + m := by omega
    rwa [harith] at heq
  · have heq := graphThreshold_completeTripartite_eq_of_odd_sum
      (a := 2 * r + 1) (b := 2 * m) (c := 2 * m) (by omega) (by omega) le_rfl
      (by rintro ⟨q, hq⟩; omega) (Or.inl ⟨m, rfl⟩)
    have harith : (2 * r + 1 + 2 * m + 2) / 2 = r + m + 1 := by omega
    rwa [harith] at heq

/-- **Theorem 42g (universal within-1 sandwich for EVERY complete tripartite graph `K_{a, b, c}`).**
For every `1 ≤ a ≤ b ≤ c`,
`max 2 ((a + b) / 2) ≤ graphThreshold (K_{a, b, c}) ≤ (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_sandwich_all {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    max 2 ((a + b) / 2) ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ∧
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ (a + b + 2) / 2 := by
  refine ⟨?_, graphThreshold_completeTripartite_le_sum a b c⟩
  apply max_le
  · let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
    exact two_le_graphThreshold_of_triangle (completeMultipartite parts)
      (u := ⟨0, ⟨0, ha⟩⟩) (v := ⟨1, ⟨0, show 0 < parts 1 by change 0 < b; omega⟩⟩)
      (w := ⟨2, ⟨0, show 0 < parts 2 by change 0 < c; omega⟩⟩)
      (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide) (show (2 : Fin 3) ≠ 0 by decide)
  · by_cases hab4 : a + b < 4
    · let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
      have htri : 2 ≤ graphThreshold (completeMultipartite parts) :=
        two_le_graphThreshold_of_triangle (completeMultipartite parts)
          (u := ⟨0, ⟨0, ha⟩⟩) (v := ⟨1, ⟨0, show 0 < parts 1 by change 0 < b; omega⟩⟩)
          (w := ⟨2, ⟨0, show 0 < parts 2 by change 0 < c; omega⟩⟩)
          (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide) (show (2 : Fin 3) ≠ 0 by decide)
      change (a + b) / 2 ≤ graphThreshold (completeMultipartite parts)
      omega
    · by_cases ha1 : a = 1
      · subst ha1
        have h1 := graphThreshold_completeTripartite_one_eq (b := b) (c := c) (by omega) (by omega)
        rw [min_eq_left hbc] at h1
        exact le_trans (by omega) h1.ge
      · by_cases hodd_ab : ¬ 2 ∣ (a + b)
        · by_cases hc_even : 2 ∣ c
          · rw [graphThreshold_completeTripartite_eq_of_odd_sum ha hab hbc hodd_ab (Or.inl hc_even)]
            omega
          · by_cases hlt : b < c
            · rw [graphThreshold_completeTripartite_eq_of_odd_sum ha hab hbc hodd_ab (Or.inr hlt)]
              omega
            · have hceq : b = c := by omega
              subst hceq
              have hb_odd : ¬ 2 ∣ b := hc_even
              have ha_even : 2 ∣ a := by
                rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
                · exact ⟨r, by omega⟩
                · rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
                  · exact absurd ⟨m, by omega⟩ hb_odd
                  · exact absurd ⟨r + m + 1, by omega⟩ hodd_ab
              have hsub := completeTripartite_mono (show a ≤ a by omega)
                (show b - 1 ≤ b by omega) (show b - 1 ≤ b by omega)
              rcases ha_even with ⟨r, hr⟩
              rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact absurd ⟨m, by omega⟩ hb_odd
              · have h1 : a = 2 * r := by omega
                have h2 : b - 1 = 2 * m := by omega
                have heq := graphThreshold_completeTripartite_even_diag_eq
                  (r := r) (m := m) (by omega) (by omega)
                rw [← h1, ← h2] at heq
                rw [heq] at hsub
                omega
        · have hab_even : 2 ∣ (a + b) := by
            rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
            · exact ⟨m, by omega⟩
            · exfalso; exact hodd_ab (by omega)
          by_cases hc_even : 2 ∣ c
          · have hsub := completeTripartite_mono (a₁ := a - 1) (b₁ := b) (c₁ := c)
              (a₂ := a) (b₂ := b) (c₂ := c) (by omega) le_rfl le_rfl
            have heq := graphThreshold_completeTripartite_eq_of_odd_sum
              (a := a - 1) (b := b) (c := c) (by omega) (by omega) hbc
              (by rcases hab_even with ⟨q, hq⟩; rintro ⟨m, hm⟩; omega) (Or.inl hc_even)
            rw [heq] at hsub
            omega
          · by_cases hlarge : a + b - 1 ≤ c
            · have heq := graphThreshold_completeTripartite_eq_of_large_third (a := a) (b := b)
                (c := c) ha (by omega) (by rcases hab_even with ⟨q, hq⟩; omega)
              exact le_trans (by omega) heq.ge
            · let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
              have hsum : ∑ i : Fin 3, parts i = a + b + c := by
                rw [Fin.sum_univ_three]
              have hge := graphThreshold_completeMultipartite_ge_odd parts
                (k := (a + b) / 2 - 1) (by omega) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
                (by decide) (by decide) (by decide) ha
                (show 1 ≤ parts 1 by change 1 ≤ b; omega)
                (show 1 ≤ parts 2 by change 1 ≤ c; omega)
                (by rw [hsum]; rcases hab_even with ⟨q, hq⟩; rintro ⟨m, hm⟩; exact hc_even ⟨m - q, by omega⟩)
                (by
                  intro ⟨i, hi⟩
                  rw [hsum]
                  match i with
                  | 0 => simp [parts]; omega
                  | 1 => simp [parts]; omega
                  | 2 => simp [parts]; omega)
                (by
                  intro ⟨i, hi⟩ _
                  rw [hsum]
                  match i with
                  | 0 => simp [parts]; omega
                  | 1 => simp [parts]; omega
                  | 2 => simp [parts]; omega)
                (by
                  intro ⟨i, hi⟩
                  rw [hsum]
                  match i with
                  | 0 => simp [parts]; omega
                  | 1 => simp [parts]; omega
                  | 2 => simp [parts]; omega)
              change (a + b) / 2 ≤ graphThreshold (completeMultipartite parts)
              omega
/-! ### Part 6: Complete `r`-partite (`r ≥ 4` and balanced) theorems (Theorem 42h–42j) -/

private lemma completeMultipartite_mono {r : ℕ} {a b : Fin r → ℕ} (hle : ∀ i, a i ≤ b i) :
    graphThreshold (completeMultipartite a) ≤ graphThreshold (completeMultipartite b) := by
  let f : ((i : Fin r) × Fin (a i)) → ((i : Fin r) × Fin (b i)) :=
    fun v ↦ ⟨v.1, ⟨v.2.val, lt_of_lt_of_le v.2.isLt (hle v.1)⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hi : i = j := (Sigma.mk.inj h).1
    subst hi
    have hx : x.val = y.val := congrArg (Fin.val (n := b i)) (eq_of_heq (Sigma.mk.inj h).2)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hx))
  exact graphThreshold_le (graphThreshold_spec _).1
    ((graphThreshold_spec _).2.of_injective f hf_inj fun _ _ h ↦ h)

/-- **Theorem 42h (exact balanced even complete quadripartite threshold `K(K_{2m, 2m, 2m, 2m}) = 3m`).**
For every `m ≥ 1`, `graphThreshold (completeMultipartite (fun _ : Fin 4 ↦ 2 * m)) = 3 * m`. -/
theorem graphThreshold_completeQuadripartite_even_eq {m : ℕ} (hm : 1 ≤ m) :
    graphThreshold (completeMultipartite (fun _ : Fin 4 ↦ 2 * m)) = 3 * m := by
  apply le_antisymm
  · refine graphThreshold_completeMultipartite_le_even (fun _ : Fin 4 ↦ 2 * m) ?_ (by omega) ?_
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact ⟨4 * m, by omega⟩
    · intro v
      rw [completeMultipartite_degree]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  · let a' : Fin 4 → ℕ := fun i ↦ if i = (3 : Fin 4) then 2 * m - 1 else 2 * m
    have hmono : graphThreshold (completeMultipartite a') ≤
        graphThreshold (completeMultipartite (fun _ : Fin 4 ↦ 2 * m)) :=
      completeMultipartite_mono fun i ↦ by
        simp only [a']; split_ifs <;> omega
    have hsum : ∑ i : Fin 4, a' i = 8 * m - 1 := by
      rw [Fin.sum_univ_four]
      simp only [a', show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
      omega
    have hge := graphThreshold_completeMultipartite_ge_odd a' (k := 3 * m - 1) (by omega)
      (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide) (by decide)
      (by simp [a']; omega) (by simp [a']; omega) (by simp [a']; omega)
      (by rw [hsum]; rintro ⟨q, hq⟩; omega)
      (by
        rintro ⟨i, hi⟩; rw [hsum]
        match i with
        | 0 => simp [a']; omega
        | 1 => simp [a']; omega
        | 2 => simp [a']; omega
        | 3 => simp [a']; omega)
      (by
        rintro ⟨i, hi⟩ _; rw [hsum]
        match i with
        | 0 => simp [a']; omega
        | 1 => simp [a']; omega
        | 2 => simp [a']; omega
        | 3 => simp [a']; omega)
      (by
        rintro ⟨i, hi⟩; rw [hsum]
        match i with
        | 0 => simp [a']; omega
        | 1 => simp [a']; omega
        | 2 => simp [a']; omega
        | 3 => simp [a']; omega)
    have harith : 3 * m - 1 + 1 = 3 * m := by omega
    rw [harith] at hge
    exact hge.trans hmono

/-- **Theorem 42i (universal within-1 sandwich for ALL balanced even complete `r`-partite graphs).**
For every `r ≥ 3` and `m ≥ 1`,
`(r - 1) * m - 1 ≤ K(K_{(2m)^r}) ≤ (r - 1) * m`
(exact `(r - 1) * m` at `r = 3` by Theorem 19 and at `r = 4` by Theorem 42h). -/
theorem graphThreshold_completeMultipartite_balanced_even_sandwich {r m : ℕ}
    (hr : 3 ≤ r) (hm : 1 ≤ m) :
    (r - 1) * m - 1 ≤ graphThreshold (completeMultipartite (fun _ : Fin r ↦ 2 * m)) ∧
    graphThreshold (completeMultipartite (fun _ : Fin r ↦ 2 * m)) ≤ (r - 1) * m := by
  have hrm_pos : 1 ≤ (r - 1) * m := by
    have h1 : 1 ≤ r - 1 := by omega
    calc 1 = 1 * 1 := rfl
      _ ≤ (r - 1) * m := Nat.mul_le_mul h1 hm
  have hup : graphThreshold (completeMultipartite (fun _ : Fin r ↦ 2 * m)) ≤ (r - 1) * m := by
    refine graphThreshold_completeMultipartite_le_even (fun _ : Fin r ↦ 2 * m) ?_ hrm_pos ?_
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact ⟨r * m, by rw [Nat.mul_left_comm]⟩
    · intro v
      rw [completeMultipartite_degree]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : r * (2 * m) - 2 * m = 2 * ((r - 1) * m) := by
        cases r with
        | zero => omega
        | succ r' =>
          rw [Nat.succ_mul, Nat.add_sub_cancel, Nat.succ_sub_one, Nat.mul_left_comm]
      omega
  refine ⟨?_, hup⟩
  by_cases hr3 : r = 3
  · subst hr3
    have heq := graphThreshold_completeTripartite_even_diag_eq (r := m) (m := m) hm le_rfl
    have hmono : graphThreshold (completeMultipartite (fun i : Fin 3 ↦
          match i.val with | 0 => 2 * m | 1 => 2 * m | _ => 2 * m)) ≤
        graphThreshold (completeMultipartite (fun _ : Fin 3 ↦ 2 * m)) :=
      completeMultipartite_mono fun ⟨i, hi⟩ ↦ by
        match i with | 0 => exact le_rfl | 1 => exact le_rfl | 2 => exact le_rfl
    rw [heq] at hmono
    omega
  · have hr4 : 4 ≤ r := by omega
    letI : Nonempty ((i : Fin r) × Fin (2 * m)) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
    have hcard : Fintype.card ((i : Fin r) × Fin (2 * m)) = r * (2 * m) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have heven : 2 ∣ Fintype.card ((i : Fin r) × Fin (2 * m)) := by
      rw [hcard]; exact ⟨r * m, by rw [Nat.mul_left_comm]⟩
    have hdeg_eq : ∀ v : (i : Fin r) × Fin (2 * m),
        (completeMultipartite (fun _ : Fin r ↦ 2 * m)).degree v = (r - 1) * (2 * m) := by
      intro v
      rw [completeMultipartite_degree]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      cases r with
      | zero => omega
      | succ r' => simp [Nat.succ_mul]
    have hlow := graphThreshold_ge_of_even_minDeg
      (G := completeMultipartite (fun _ : Fin r ↦ 2 * m)) (d := (r - 1) * (2 * m))
      heven
      (by
        rw [hcard]
        have : r * (2 * m) + 4 ≤ 2 * ((r - 1) * (2 * m)) := by
          cases r with
          | zero => omega
          | succ r' =>
            have hr' : 3 ≤ r' := by omega
            have hmul1 : 3 * (2 * m) ≤ r' * (2 * m) := Nat.mul_le_mul_right (2 * m) hr'
            have hmul : 2 * m + 4 ≤ r' * (2 * m) := by omega
            rw [Nat.succ_sub_one, Nat.succ_mul]
            omega
        exact this)
      (fun v ↦ (hdeg_eq v).ge)
    have harith : ((r - 1) * (2 * m) - 1) / 2 = (r - 1) * m - 1 := by
      have hmul : (r - 1) * (2 * m) = 2 * ((r - 1) * m) := by rw [Nat.mul_left_comm]
      rw [hmul]; omega
    rwa [harith] at hlow

/-- **Theorem 42j (universal within-1 sandwich for ALL balanced odd complete `r`-partite graphs, `r ≥ 4`).**
For every `r ≥ 4` and every odd `t ≥ 1`,
`(r - 1) * t / 2 ≤ K(K_{t^r}) ≤ (r - 1) * t / 2 + 1`. -/
theorem graphThreshold_completeMultipartite_balanced_odd_sandwich {r t : ℕ}
    (hr : 4 ≤ r) (ht : 1 ≤ t) (ht_odd : ¬ 2 ∣ t) :
    (r - 1) * t / 2 ≤ graphThreshold (completeMultipartite (fun _ : Fin r ↦ t)) ∧
    graphThreshold (completeMultipartite (fun _ : Fin r ↦ t)) ≤ (r - 1) * t / 2 + 1 := by
  have hcard : Fintype.card ((i : Fin r) × Fin t) = r * t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdeg_eq : ∀ v : (i : Fin r) × Fin t,
      (completeMultipartite (fun _ : Fin r ↦ t)).degree v = (r - 1) * t := by
    intro v
    rw [completeMultipartite_degree]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases r with
    | zero => omega
    | succ r' => simp [Nat.succ_mul]
  have hup : graphThreshold (completeMultipartite (fun _ : Fin r ↦ t)) ≤ (r - 1) * t / 2 + 1 := by
    have hle : graphThreshold (completeMultipartite (fun _ : Fin r ↦ t)) ≤ ((r - 1) * t + 2) / 2 :=
      graphThreshold_le (by omega) fun p ↦
        exists_isKStable_of_rank_self_le _ p.rank _ p.rank_pos fun i ↦ by
          have h1 := p.rank_self i; have h2 := hdeg_eq i; omega
    have harith : ((r - 1) * t + 2) / 2 = (r - 1) * t / 2 + 1 := by omega
    rwa [harith] at hle
  refine ⟨?_, hup⟩
  by_cases hr_even : 2 ∣ r
  · by_cases h41 : r = 4 ∧ t = 1
    · rcases h41 with ⟨rfl, rfl⟩
      have htri : 2 ≤ graphThreshold (completeMultipartite (fun _ : Fin 4 ↦ 1)) :=
        two_le_graphThreshold_of_triangle _
          (u := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩)
          (v := ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩)
          (w := ⟨⟨2, by omega⟩, ⟨0, by omega⟩⟩)
          (by decide) (by decide) (by decide)
      omega
    · letI : Nonempty ((i : Fin r) × Fin t) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
      have hcard_even : 2 ∣ Fintype.card ((i : Fin r) × Fin t) := by
        rw [hcard]; exact dvd_mul_of_dvd_left hr_even t
      have hcond : Fintype.card ((i : Fin r) × Fin t) + 4 ≤ 2 * ((r - 1) * t) := by
        rw [hcard]
        have hr_sub : 2 * ((r - 1) * t) = 2 * (r * t) - 2 * t := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.succ_mul]; omega
        have hbig : 2 * t + 4 ≤ r * t := by
          rcases hr_even with ⟨q, hq⟩
          by_cases hq2 : q = 2
          · have hr4' : r = 4 := by omega
            have ht3 : 3 ≤ t := by
              rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact absurd ⟨m, by omega⟩ ht_odd
              · have : t ≠ 1 := fun h ↦ h41 ⟨hr4', h⟩
                omega
            rw [hr4']; omega
          · have hr6 : 6 ≤ r := by omega
            have h6t : 6 * t ≤ r * t := Nat.mul_le_mul_right t hr6
            omega
        have hle2 : 2 * t ≤ 2 * (r * t) := by
          have : 1 * t ≤ r * t := Nat.mul_le_mul_right t (by omega)
          omega
        omega
      have hlow := graphThreshold_ge_of_even_minDeg
        (G := completeMultipartite (fun _ : Fin r ↦ t)) (d := (r - 1) * t)
        hcard_even hcond (fun v ↦ (hdeg_eq v).ge)
      have hd_odd : ¬ 2 ∣ (r - 1) * t := by
        intro hdvd
        have h0 : ((r - 1) * t) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1 : (r - 1) % 2 = 1 := by rcases hr_even with ⟨q, hq⟩; omega
        have h2 : t % 2 = 1 := by
          rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact absurd ⟨m, by omega⟩ ht_odd
          · omega
        rw [Nat.mul_mod, h1, h2] at h0
        omega
      have harith : ((r - 1) * t - 1) / 2 = (r - 1) * t / 2 := by
        rcases Nat.even_or_odd ((r - 1) * t) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact absurd ⟨m, by omega⟩ hd_odd
        · omega
      rwa [harith] at hlow
  · have hcard_odd : ¬ 2 ∣ Fintype.card ((i : Fin r) × Fin t) := by
      rw [hcard]
      intro hdvd
      have h0 : (r * t) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h1 : r % 2 = 1 := by
        rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact absurd ⟨q, by omega⟩ hr_even
        · omega
      have h2 : t % 2 = 1 := by
        rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact absurd ⟨m, by omega⟩ ht_odd
        · omega
      rw [Nat.mul_mod, h1, h2] at h0
      omega
    have hr5 : 5 ≤ r := by
      rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact absurd ⟨q, by omega⟩ hr_even
      · omega
    have hcond : Fintype.card ((i : Fin r) × Fin t) + 3 ≤ 2 * ((r - 1) * t) := by
      rw [hcard]
      cases r with
      | zero => omega
      | succ r' =>
        have hr' : 4 ≤ r' := by omega
        have h4t : 4 * t ≤ r' * t := Nat.mul_le_mul_right t hr'
        rw [Nat.succ_sub_one, Nat.succ_mul]
        omega
    exact graphThreshold_ge_of_odd_minDeg
      (G := completeMultipartite (fun _ : Fin r ↦ t)) (d := (r - 1) * t)
      hcard_odd hcond (fun v ↦ (hdeg_eq v).ge)

end BalancedOrientation

end Roommates
