import RoommatesGraph.Defs
import RoommatesGraph.Mono
import RoommatesGraph.Obstruction
import RoommatesGraph.Upper
import RoommatesGraph.Multipartite
import RoommatesGraph.EvenDense4
import RoommatesGraph.EvenMultipartite
import RoommatesGraph.ThreeColorableBound
import RoommatesGraph.ThreeColorableSharp
import RoommatesGraph.OddTripartiteThree
import RoommatesGraph.EvenTripartite
import RoommatesGraph.BalancedOrientation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relaxed orientations, Hakimi cut obstructions, sharper dense lower bounds, and complete tripartite thresholds (Theorem 43)
-/

namespace Roommates

section RelaxedOrientationCore

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Number of unordered edges of `H` having at least one endpoint in `S`. -/
def touchEdges (H : SimpleGraph α) [DecidableRel H.Adj] (S : Finset α) : ℕ :=
  (H.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e).card

private def ValidROri (H : SimpleGraph α) : Type _ :=
  { f : α → α → Bool //
    (∀ u v, f u v = true → H.Adj u v) ∧
    (∀ u v, f u v = true → f v u = false) ∧
    (∀ u v, H.Adj u v → f u v = true ∨ f v u = true) }

private def ValidDon (cap : ι → ℕ) (canDonate : ι → α → Prop) : Type _ :=
  { d : ι → α → Bool //
    (∀ r x, d r x = true → canDonate r x) ∧
    (∀ r, (Finset.univ.filter fun x ↦ d r x = true).card ≤ cap r) }

private instance (H : SimpleGraph α) [DecidableRel H.Adj] : Fintype (ValidROri H) := by
  unfold ValidROri; infer_instance

private instance (cap : ι → ℕ) (canDonate : ι → α → Prop)
    [∀ r, DecidablePred (canDonate r)] : Fintype (ValidDon cap canDonate) := by
  unfold ValidDon; infer_instance

omit [DecidableEq α] in
private lemma validROri_nonempty (H : SimpleGraph α) [DecidableRel H.Adj] :
    Nonempty (ValidROri H) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨⟨fun u v ↦ decide (H.Adj u v ∧ (e u).val < (e v).val), ?_, ?_, ?_⟩⟩
  · intro u v h; exact (of_decide_eq_true h).1
  · intro u v h
    have h1 := of_decide_eq_true h
    rw [decide_eq_false_iff_not]; intro h2; omega
  · intro u v hadj
    have hne : (e u).val ≠ (e v).val := fun heq ↦ H.ne_of_adj hadj (e.injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact decide_eq_true ⟨hadj, hlt⟩
    · right; exact decide_eq_true ⟨hadj.symm, hgt⟩

omit [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private lemma validDon_nonempty (cap : ι → ℕ) (canDonate : ι → α → Prop) :
    Nonempty (ValidDon cap canDonate) :=
  ⟨⟨fun _ _ ↦ false, fun _ _ h ↦ Bool.noConfusion h, fun _ ↦ by simp⟩⟩

private def rOut (f : α → α → Bool) (x : α) : ℕ :=
  (Finset.univ.filter fun y ↦ f x y = true).card

private def dIn (d : ι → α → Bool) (x : α) : ℕ :=
  (Finset.univ.filter fun r ↦ d r x = true).card

private def dCard (d : ι → α → Bool) (r : ι) : ℕ :=
  (Finset.univ.filter fun x ↦ d r x = true).card

private def rSup (f : α → α → Bool) (d : ι → α → Bool) (x : α) : ℕ :=
  rOut f x + dIn d x

private def rDeficit (t : α → ℕ) (f : α → α → Bool) (d : ι → α → Bool) : ℕ :=
  ∑ x : α, (t x - rSup f d x)

private def flipREdge {H : SimpleGraph α} (f : ValidROri H) (x y : α)
    (hfyx : f.1 y x = true) : ValidROri H := by
  let g : α → α → Bool := fun u v ↦
    if u = x ∧ v = y then true else if u = y ∧ v = x then false else f.1 u v
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u v h
    dsimp only [g] at h
    by_cases h1 : u = x ∧ v = y
    · rcases h1 with ⟨rfl, rfl⟩; exact (f.2.1 v u hfyx).symm
    · rw [if_neg h1] at h
      by_cases h2 : u = y ∧ v = x
      · rw [if_pos h2] at h; exact Bool.noConfusion h
      · rw [if_neg h2] at h; exact f.2.1 u v h
  · intro u v h
    have hxy : x ≠ y := (f.2.1 y x hfyx).ne.symm
    dsimp only [g] at h ⊢
    by_cases h1 : u = x ∧ v = y
    · rcases h1 with ⟨rfl, rfl⟩; simp [hxy.symm]
    · rw [if_neg h1] at h
      by_cases h2 : u = y ∧ v = x
      · rw [if_pos h2] at h; exact Bool.noConfusion h
      · rw [if_neg h2] at h
        have h1' : ¬ (v = x ∧ u = y) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
        have h2' : ¬ (v = y ∧ u = x) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
        rw [if_neg h1', if_neg h2']
        exact f.2.2.1 u v h
  · intro u v hadj
    dsimp only [g]
    by_cases h1 : u = x ∧ v = y
    · left; exact if_pos h1
    · by_cases h2 : u = y ∧ v = x
      · right; exact if_pos ⟨h2.2, h2.1⟩
      · have h1' : ¬ (v = x ∧ u = y) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
        have h2' : ¬ (v = y ∧ u = x) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
        rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
        exact f.2.2.2 u v hadj

private lemma rOut_flipREdge {H : SimpleGraph α} (f : ValidROri H) (x y : α)
    (hfyx : f.1 y x = true) :
    rOut (flipREdge f x y hfyx).1 x = rOut f.1 x + 1 ∧
    rOut (flipREdge f x y hfyx).1 y + 1 = rOut f.1 y ∧
    ∀ w, w ≠ x → w ≠ y → rOut (flipREdge f x y hfyx).1 w = rOut f.1 w := by
  have hxy : x ≠ y := (f.2.1 y x hfyx).ne.symm
  have hfxy : f.1 x y = false := f.2.2.1 y x hfyx
  refine ⟨?_, ?_, ?_⟩
  · have hset : (Finset.univ.filter fun w ↦ (flipREdge f x y hfyx).1 x w = true) =
        insert y (Finset.univ.filter fun w ↦ f.1 x w = true) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipREdge]
      by_cases hwy : w = y
      · subst hwy; simp
      · simp [hwy, hxy]
    have hny : y ∉ Finset.univ.filter (fun w ↦ f.1 x w = true) := by simp [hfxy]
    rw [rOut, hset, Finset.card_insert_of_notMem hny, rOut]
  · have hset : (Finset.univ.filter fun w ↦ (flipREdge f x y hfyx).1 y w = true) =
        (Finset.univ.filter fun w ↦ f.1 y w = true).erase x := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipREdge]
      by_cases hwx : w = x
      · subst hwx; simp [hxy.symm]
      · simp [hwx, hxy.symm]
    have hmx : x ∈ Finset.univ.filter (fun w ↦ f.1 y w = true) := by simp [hfyx]
    rw [rOut, hset, Finset.card_erase_add_one hmx]
    rfl
  · intro w hwx hwy
    unfold rOut; congr 1; ext z; simp [flipREdge, hwx, hwy]

private def swapDon {cap : ι → ℕ} {canDonate : ι → α → Prop}
    (d : ValidDon cap canDonate) (r : ι) (x y : α)
    (hcan : canDonate r x) (hdx : d.1 r x = false) (hdy : d.1 r y = true) :
    ValidDon cap canDonate := by
  have hxy : x ≠ y := by intro h; subst h; rw [hdx] at hdy; exact Bool.noConfusion hdy
  let d' : ι → α → Bool := fun r' z ↦
    if r' = r ∧ z = x then true else if r' = r ∧ z = y then false else d.1 r' z
  refine ⟨d', ?_, ?_⟩
  · intro r' z h
    dsimp only [d'] at h
    by_cases h1 : r' = r ∧ z = x
    · rcases h1 with ⟨rfl, rfl⟩; exact hcan
    · rw [if_neg h1] at h
      by_cases h2 : r' = r ∧ z = y
      · rw [if_pos h2] at h; exact Bool.noConfusion h
      · rw [if_neg h2] at h; exact d.2.1 r' z h
  · intro r'
    by_cases hr : r' = r
    · subst hr
      have hset : (Finset.univ.filter fun z ↦ d' r' z = true) =
          insert x ((Finset.univ.filter fun z ↦ d.1 r' z = true).erase y) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, d']
        by_cases hzx : z = x
        · subst hzx; simp
        · by_cases hzy : z = y
          · subst hzy; simp [hxy.symm]
          · simp [hzx, hzy]
      have hnx : x ∉ (Finset.univ.filter fun z ↦ d.1 r' z = true).erase y := by simp [hdx]
      have hmy : y ∈ Finset.univ.filter fun z ↦ d.1 r' z = true := by simp [hdy]
      rw [hset, Finset.card_insert_of_notMem hnx, Finset.card_erase_add_one hmy]
      exact d.2.2 r'
    · have hset : (Finset.univ.filter fun z ↦ d' r' z = true) =
          Finset.univ.filter fun z ↦ d.1 r' z = true := by
        ext z; simp [d', hr]
      rw [hset]; exact d.2.2 r'

private lemma dIn_swapDon {cap : ι → ℕ} {canDonate : ι → α → Prop}
    (d : ValidDon cap canDonate) (r : ι) (x y : α)
    (hcan : canDonate r x) (hdx : d.1 r x = false) (hdy : d.1 r y = true) :
    dIn (swapDon d r x y hcan hdx hdy).1 x = dIn d.1 x + 1 ∧
    dIn (swapDon d r x y hcan hdx hdy).1 y + 1 = dIn d.1 y ∧
    ∀ w, w ≠ x → w ≠ y → dIn (swapDon d r x y hcan hdx hdy).1 w = dIn d.1 w := by
  have hxy : x ≠ y := by intro h; subst h; rw [hdx] at hdy; exact Bool.noConfusion hdy
  refine ⟨?_, ?_, ?_⟩
  · have hset : (Finset.univ.filter fun r' ↦ (swapDon d r x y hcan hdx hdy).1 r' x = true) =
        insert r (Finset.univ.filter fun r' ↦ d.1 r' x = true) := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, swapDon]
      by_cases hr : r' = r
      · subst hr; simp
      · simp [hr]
    have hnr : r ∉ Finset.univ.filter (fun r' ↦ d.1 r' x = true) := by simp [hdx]
    rw [dIn, hset, Finset.card_insert_of_notMem hnr, dIn]
  · have hset : (Finset.univ.filter fun r' ↦ (swapDon d r x y hcan hdx hdy).1 r' y = true) =
        (Finset.univ.filter fun r' ↦ d.1 r' y = true).erase r := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, swapDon]
      by_cases hr : r' = r
      · subst hr; simp [hxy.symm]
      · simp [hr]
    have hmr : r ∈ Finset.univ.filter (fun r' ↦ d.1 r' y = true) := by simp [hdy]
    rw [dIn, hset, Finset.card_erase_add_one hmr]
    rfl
  · intro w hwx hwy
    unfold dIn; congr 1; ext r'; simp [swapDon, hwx, hwy]

private def addDon {cap : ι → ℕ} {canDonate : ι → α → Prop}
    (d : ValidDon cap canDonate) (r : ι) (z : α)
    (hcan : canDonate r z) (hdz : d.1 r z = false) (hlt : dCard d.1 r < cap r) :
    ValidDon cap canDonate := by
  let d' : ι → α → Bool := fun r' w ↦ if r' = r ∧ w = z then true else d.1 r' w
  refine ⟨d', ?_, ?_⟩
  · intro r' w h
    dsimp only [d'] at h
    by_cases h1 : r' = r ∧ w = z
    · rcases h1 with ⟨rfl, rfl⟩; exact hcan
    · rw [if_neg h1] at h; exact d.2.1 r' w h
  · intro r'
    by_cases hr : r' = r
    · subst hr
      have hset : (Finset.univ.filter fun w ↦ d' r' w = true) =
          insert z (Finset.univ.filter fun w ↦ d.1 r' w = true) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, d']
        by_cases hwz : w = z
        · subst hwz; simp
        · simp [hwz]
      have hnz : z ∉ Finset.univ.filter fun w ↦ d.1 r' w = true := by simp [hdz]
      rw [hset, Finset.card_insert_of_notMem hnz]
      exact hlt
    · have hset : (Finset.univ.filter fun w ↦ d' r' w = true) =
          Finset.univ.filter fun w ↦ d.1 r' w = true := by
        ext w; simp [d', hr]
      rw [hset]; exact d.2.2 r'

private lemma dIn_addDon {cap : ι → ℕ} {canDonate : ι → α → Prop}
    (d : ValidDon cap canDonate) (r : ι) (z : α)
    (hcan : canDonate r z) (hdz : d.1 r z = false) (hlt : dCard d.1 r < cap r) :
    dIn (addDon d r z hcan hdz hlt).1 z = dIn d.1 z + 1 ∧
    ∀ w, w ≠ z → dIn (addDon d r z hcan hdz hlt).1 w = dIn d.1 w := by
  refine ⟨?_, ?_⟩
  · have hset : (Finset.univ.filter fun r' ↦ (addDon d r z hcan hdz hlt).1 r' z = true) =
        insert r (Finset.univ.filter fun r' ↦ d.1 r' z = true) := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, addDon]
      by_cases hr : r' = r
      · subst hr; simp
      · simp [hr]
    have hnr : r ∉ Finset.univ.filter fun r' ↦ d.1 r' z = true := by simp [hdz]
    rw [dIn, hset, Finset.card_insert_of_notMem hnr, dIn]
  · intro w hwz
    unfold dIn; congr 1; ext r'; simp [addDon, hwz]

private def AugStep (f : α → α → Bool) (d : ι → α → Bool)
    (canDonate : ι → α → Prop) (x y : α) : Prop :=
  f y x = true ∨ ∃ r : ι, canDonate r x ∧ d r x = false ∧ d r y = true

/-- Transfer `+1` supply from `l.getLast` to `l.head` along a shortest augmenting path `l`. -/
private lemma exists_chain_transfer {H : SimpleGraph α} [DecidableRel H.Adj]
    {cap : ι → ℕ} {canDonate : ι → α → Prop} :
    ∀ (n : ℕ) (f : ValidROri H) (d : ValidDon cap canDonate)
      (l : List α) (hne : l ≠ []),
      l.length = n → 2 ≤ l.length →
      l.IsChain (AugStep f.1 d.1 canDonate) →
      (∀ l' : List α, ∀ hne' : l' ≠ [],
        l'.head hne' = l.head hne →
        l'.getLast hne' = l.getLast hne →
        l'.IsChain (AugStep f.1 d.1 canDonate) →
        l.length ≤ l'.length) →
      ∃ (f' : ValidROri H) (d' : ValidDon cap canDonate),
        rSup f'.1 d'.1 (l.head hne) = rSup f.1 d.1 (l.head hne) + 1 ∧
        rSup f'.1 d'.1 (l.getLast hne) + 1 = rSup f.1 d.1 (l.getLast hne) ∧
        ∀ w, w ≠ l.head hne → w ≠ l.getLast hne → rSup f'.1 d'.1 w = rSup f.1 d.1 w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f d l hne hn hl hchain hmin
    match l with
    | [] => exact absurd rfl hne
    | [_] => simp at hl
    | [u, v] =>
      simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
      have hstep : AugStep f.1 d.1 canDonate u v := (List.isChain_cons_cons.mp hchain).1
      rcases hstep with hfvu | ⟨r, hcan, hdu, hdv⟩
      · refine ⟨flipREdge f u v hfvu, d, ?_, ?_, ?_⟩
        · have h := (rOut_flipREdge f u v hfvu).1; unfold rSup; omega
        · have h := (rOut_flipREdge f u v hfvu).2.1; unfold rSup; omega
        · intro w hwu hwv; have h := (rOut_flipREdge f u v hfvu).2.2 w hwu hwv; unfold rSup; omega
      · refine ⟨f, swapDon d r u v hcan hdu hdv, ?_, ?_, ?_⟩
        · have h := (dIn_swapDon d r u v hcan hdu hdv).1; unfold rSup; omega
        · have h := (dIn_swapDon d r u v hcan hdu hdv).2.1; unfold rSup; omega
        · intro w hwu hwv; have h := (dIn_swapDon d r u v hcan hdu hdv).2.2 w hwu hwv; unfold rSup; omega
    | u :: v :: w :: rest =>
      have hstep : AugStep f.1 d.1 canDonate u v := (List.isChain_cons_cons.mp hchain).1
      have htail_chain : (v :: w :: rest).IsChain (AugStep f.1 d.1 canDonate) :=
        (List.isChain_cons_cons.mp hchain).2
      have hlast_eq : (u :: v :: w :: rest).getLast hne =
          (v :: w :: rest).getLast (by simp) := by simp
      have hu_not_tail : u ∉ (v :: w :: rest) := by
        intro hu_mem
        obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hu_mem
        have hl₂_ne : (u :: l₂) ≠ [] := by simp
        have hl₂_chain : (u :: l₂).IsChain (AugStep f.1 d.1 canDonate) := by
          rw [heq] at htail_chain
          exact (List.isChain_append.mp htail_chain).2.1
        have hl₂_last : (u :: l₂).getLast hl₂_ne = (u :: v :: w :: rest).getLast hne := by
          rw [hlast_eq]
          have h := congrArg List.getLast? heq
          rw [List.getLast?_eq_some_getLast (by simp), List.getLast?_append_of_ne_nil l₁ hl₂_ne,
            List.getLast?_eq_some_getLast hl₂_ne] at h
          exact Option.some.inj h.symm
        have hle := hmin (u :: l₂) hl₂_ne rfl hl₂_last hl₂_chain
        have hlen : (v :: w :: rest).length = l₁.length + (u :: l₂).length := by
          rw [heq, List.length_append]
        simp only [List.length_cons] at hle hlen
        omega
      have hu_ne_v : u ≠ v := fun h ↦ hu_not_tail (by simp [h])
      have hu_ne_last : u ≠ (v :: w :: rest).getLast (by simp) :=
        fun h ↦ hu_not_tail (h ▸ List.getLast_mem (by simp))
      have hno_short : ∀ y ∈ (w :: rest), ¬ AugStep f.1 d.1 canDonate u y := by
        intro y hy hshort
        obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hy
        have hl₂_ne : (y :: l₂) ≠ [] := by simp
        have hwr_chain : (w :: rest).IsChain (AugStep f.1 d.1 canDonate) :=
          (List.isChain_cons_cons.mp htail_chain).2
        have hl₂_chain : (y :: l₂).IsChain (AugStep f.1 d.1 canDonate) := by
          rw [heq] at hwr_chain
          exact (List.isChain_append.mp hwr_chain).2.1
        have hcand_chain : (u :: y :: l₂).IsChain (AugStep f.1 d.1 canDonate) :=
          List.isChain_cons_cons.mpr ⟨hshort, hl₂_chain⟩
        have hcand_last : (u :: y :: l₂).getLast (by simp) =
            (u :: v :: w :: rest).getLast hne := by
          simp only [List.getLast_cons_cons, hlast_eq]
          have h := congrArg List.getLast? heq
          rw [List.getLast?_eq_some_getLast (by simp), List.getLast?_append_of_ne_nil l₁ hl₂_ne,
            List.getLast?_eq_some_getLast hl₂_ne] at h
          exact Option.some.inj h.symm
        have hle := hmin (u :: y :: l₂) (by simp) rfl hcand_last hcand_chain
        have hlen : (w :: rest).length = l₁.length + (y :: l₂).length := by
          rw [heq, List.length_append]
        simp only [List.length_cons] at hle hlen
        omega
      have hstep_apply : ∃ (f₁ : ValidROri H) (d₁ : ValidDon cap canDonate),
          rSup f₁.1 d₁.1 u = rSup f.1 d.1 u + 1 ∧
          rSup f₁.1 d₁.1 v + 1 = rSup f.1 d.1 v ∧
          (∀ x, x ≠ u → x ≠ v → rSup f₁.1 d₁.1 x = rSup f.1 d.1 x) ∧
          (v :: w :: rest).IsChain (AugStep f₁.1 d₁.1 canDonate) := by
        rcases hstep with hfvu | ⟨r, hcan, hdu, hdv⟩
        · refine ⟨flipREdge f u v hfvu, d, ?_, ?_, ?_, ?_⟩
          · have h := (rOut_flipREdge f u v hfvu).1; unfold rSup; omega
          · have h := (rOut_flipREdge f u v hfvu).2.1; unfold rSup; omega
          · intro x hxu hxv; have h := (rOut_flipREdge f u v hfvu).2.2 x hxu hxv; unfold rSup; omega
          · have hpres : ∀ a b, a ∈ (v :: w :: rest) → b ∈ (v :: w :: rest) →
                AugStep f.1 d.1 canDonate a b →
                AugStep (flipREdge f u v hfvu).1 d.1 canDonate a b := by
              intro a b ha hb hab
              have hau : a ≠ u := fun h ↦ hu_not_tail (h ▸ ha)
              have hbu : b ≠ u := fun h ↦ hu_not_tail (h ▸ hb)
              rcases hab with hba | ⟨r', hr'⟩
              · left; simp [flipREdge, hau, hbu, hba]
              · right; exact ⟨r', hr'⟩
            have hwalk : ∀ (xs : List α),
                xs.IsChain (AugStep f.1 d.1 canDonate) →
                (∀ a ∈ xs, a ∈ (v :: w :: rest)) →
                xs.IsChain (AugStep (flipREdge f u v hfvu).1 d.1 canDonate) := by
              intro xs hc hsub
              induction hc with
              | nil => exact List.IsChain.nil
              | singleton a => exact List.IsChain.singleton a
              | @cons_cons a b l' hab _ ih_c =>
                refine List.isChain_cons_cons.mpr
                  ⟨hpres a b (hsub a (by simp)) (hsub b (by simp)) hab, ?_⟩
                exact ih_c (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))
            exact hwalk (v :: w :: rest) htail_chain (fun _ h ↦ h)
        · refine ⟨f, swapDon d r u v hcan hdu hdv, ?_, ?_, ?_, ?_⟩
          · have h := (dIn_swapDon d r u v hcan hdu hdv).1; unfold rSup; omega
          · have h := (dIn_swapDon d r u v hcan hdu hdv).2.1; unfold rSup; omega
          · intro x hxu hxv; have h := (dIn_swapDon d r u v hcan hdu hdv).2.2 x hxu hxv; unfold rSup; omega
          · have hpres : ∀ a b, a ∈ (v :: w :: rest) → b ∈ (w :: rest) →
                AugStep f.1 d.1 canDonate a b →
                AugStep f.1 (swapDon d r u v hcan hdu hdv).1 canDonate a b := by
              intro a b ha hb hab
              rcases hab with hba | ⟨r', hcan', hda', hdb'⟩
              · left; exact hba
              · right
                have hr'ne : r' ≠ r := by
                  intro hrr; subst hrr
                  exact hno_short b hb (Or.inr ⟨r', hcan, hdu, hdb'⟩)
                refine ⟨r', hcan', ?_, ?_⟩
                · simp [swapDon, hr'ne, hda']
                · simp [swapDon, hr'ne, hdb']
            have hmem_step : ∀ (x : α) (ys : List α),
                (x :: ys).IsChain (AugStep f.1 d.1 canDonate) →
                (∀ a ∈ (x :: ys), a ∈ (v :: w :: rest)) →
                (∀ b ∈ ys, b ∈ (w :: rest)) →
                (x :: ys).IsChain (AugStep f.1 (swapDon d r u v hcan hdu hdv).1 canDonate) := by
              intro x ys
              induction ys generalizing x with
              | nil => intro _ _ _; exact List.IsChain.singleton x
              | cons y ys' ih_ys =>
                intro hc hsub1 hsub2
                obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hc
                refine List.isChain_cons_cons.mpr
                  ⟨hpres x y (hsub1 x (by simp)) (hsub2 y (by simp)) hxy, ?_⟩
                exact ih_ys y hrest
                  (fun a ha ↦ hsub1 a (List.mem_cons_of_mem x ha))
                  (fun b hb ↦ hsub2 b (List.mem_cons_of_mem y hb))
            exact hmem_step v (w :: rest) htail_chain (fun _ h ↦ h) (fun _ h ↦ h)
      obtain ⟨f₁, d₁, hsup_u, hsup_v, hsup_oth, hchain₁⟩ := hstep_apply
      let z := (v :: w :: rest).getLast (by simp)
      have hv_ne_z : v ≠ z := by
        intro hvz
        have hcand_chain : [u, v].IsChain (AugStep f.1 d.1 canDonate) :=
          List.isChain_cons_cons.mpr ⟨hstep, List.IsChain.singleton v⟩
        have hcand_last : [u, v].getLast (by simp) = (u :: v :: w :: rest).getLast hne := by
          rw [List.getLast_cons_cons, List.getLast_singleton, hlast_eq]; exact hvz
        have hle := hmin [u, v] (by simp) rfl hcand_last hcand_chain
        simp at hle
      let P_len : ℕ → Prop := fun m ↦
        ∃ l₁ : List α, ∃ hne₁ : l₁ ≠ [],
          l₁.length = m ∧ l₁.head hne₁ = v ∧ l₁.getLast hne₁ = z ∧
          l₁.IsChain (AugStep f₁.1 d₁.1 canDonate)
      have hP_ex : ∃ m, P_len m :=
        ⟨(v :: w :: rest).length, v :: w :: rest, by simp, rfl, rfl, rfl, hchain₁⟩
      classical
      obtain ⟨l₁, hne₁, hl₁_len, hl₁_head, hl₁_last, hl₁_chain⟩ := Nat.find_spec hP_ex
      have hm₀_le : Nat.find hP_ex ≤ (v :: w :: rest).length :=
        Nat.find_min' hP_ex ⟨v :: w :: rest, by simp, rfl, rfl, rfl, hchain₁⟩
      have hm₀_ge2 : 2 ≤ l₁.length := by
        cases l₁ with
        | nil => exact absurd rfl hne₁
        | cons a l₁' =>
          cases l₁' with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hl₁_head hl₁_last
            exact absurd (hl₁_head.symm.trans hl₁_last) hv_ne_z
          | cons b l₁'' => simp
      have hl₁_min : ∀ l' : List α, ∀ hne' : l' ≠ [],
          l'.head hne' = l₁.head hne₁ →
          l'.getLast hne' = l₁.getLast hne₁ →
          l'.IsChain (AugStep f₁.1 d₁.1 canDonate) →
          l₁.length ≤ l'.length := by
        intro l' hne' hh hl' hc'
        rw [hl₁_len]
        exact Nat.find_min' hP_ex ⟨l', hne', rfl, hh.trans hl₁_head, hl'.trans hl₁_last, hc'⟩
      obtain ⟨f₂, d₂, h2_head, h2_last, h2_oth⟩ :=
        ih l₁.length (by simp only [List.length_cons] at hn hm₀_le ⊢; omega)
          f₁ d₁ l₁ hne₁ rfl hm₀_ge2 hl₁_chain hl₁_min
      rw [hl₁_head] at h2_head h2_oth
      rw [hl₁_last] at h2_last h2_oth
      refine ⟨f₂, d₂, ?_, ?_, ?_⟩
      · simp only [List.head_cons]
        rw [h2_oth u hu_ne_v hu_ne_last, hsup_u]
      · simp only [hlast_eq]
        change rSup f₂.1 d₂.1 z + 1 = rSup f.1 d.1 z
        rw [h2_last, hsup_oth z hu_ne_last.symm hv_ne_z.symm]
      · intro x hxu hxz
        simp only [List.head_cons] at hxu
        simp only [hlast_eq] at hxz
        change x ≠ z at hxz
        by_cases hxv : x = v
        · subst hxv; omega
        · rw [h2_oth x hxv hxz, hsup_oth x hxu hxv]


omit [DecidableEq ι] in
/-- **Generalized Hakimi orientation with bounded donation sources** (extending S. L. Hakimi,
*On the degrees of the vertices of a directed graph*, J. Franklin Inst. 279 (1965), 290–308).
Given a finite simple graph `H`, finite donation sources `ι` with capacities `cap` and eligibility
`canDonate`, and vertex targets `t : α → ℕ`, if every `S : Finset α` satisfies the cut inequality
`∑ x ∈ S, t x ≤ touchEdges H S + ∑ r : ι, min (cap r) (S.filter (canDonate r)).card`,
then `H` admits an asymmetric orientation `dir` and valid donations `don` meeting every target `t x`. -/
theorem exists_relaxed_orientation_of_cut (H : SimpleGraph α) [DecidableRel H.Adj]
    (cap : ι → ℕ) (canDonate : ι → α → Prop) [∀ r, DecidablePred (canDonate r)]
    (t : α → ℕ)
    (hcut : ∀ S : Finset α,
      ∑ x ∈ S, t x ≤ touchEdges H S + ∑ r : ι, min (cap r) (S.filter fun x ↦ canDonate r x).card) :
    ∃ (dir : α → α → Bool) (don : ι → α → Bool),
      (∀ u v, dir u v = true → H.Adj u v) ∧
      (∀ u v, dir u v = true → dir v u = false) ∧
      (∀ u v, H.Adj u v → dir u v = true ∨ dir v u = true) ∧
      (∀ r x, don r x = true → canDonate r x) ∧
      (∀ r, (Finset.univ.filter fun x ↦ don r x = true).card ≤ cap r) ∧
      (∀ x, t x ≤ (Finset.univ.filter fun y ↦ dir x y = true).card +
                  (Finset.univ.filter fun r ↦ don r x = true).card) := by
  classical
  letI : Nonempty (ValidROri H × ValidDon cap canDonate) :=
    ⟨(Classical.choice (validROri_nonempty H), Classical.choice (validDon_nonempty cap canDonate))⟩
  obtain ⟨⟨f₀, d₀⟩, _, hmin_def⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (ValidROri H × ValidDon cap canDonate))
      (fun p ↦ rDeficit t p.1.1 p.2.1) Finset.univ_nonempty
  -- Helper: if `rDeficit t f' d' < rDeficit t f₀ d₀`, contradiction!
  have hno_drop : ∀ (f' : ValidROri H) (d' : ValidDon cap canDonate),
      ¬ (rDeficit t f'.1 d'.1 < rDeficit t f₀.1 d₀.1) := fun f' d' hlt ↦
    not_lt_of_ge (hmin_def (f', d') (Finset.mem_univ _)) hlt
  -- Prove `rDeficit t f₀ d₀ = 0`, i.e., `∀ x, t x ≤ rSup f₀ d₀ x`.
  have hsat : ∀ x, t x ≤ rSup f₀.1 d₀.1 x := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨v₀, hv₀⟩ := hnot
    -- Reachable set `S` from `v₀` via `AugStep f₀ d₀ canDonate`.
    let Reach : α → Prop := Relation.ReflTransGen (AugStep f₀.1 d₀.1 canDonate) v₀
    let S : Finset α := Finset.univ.filter fun x ↦ Reach x
    have hv₀_S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hS_closed : ∀ x ∈ S, ∀ y, AugStep f₀.1 d₀.1 canDonate x y → y ∈ S := by
      intro x hx y hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2 hxy⟩
    -- Extract a list path for any `z ∈ S`.
    have hpath_of_reach : ∀ z, Reach z →
        ∃ l : List α, ∃ hne : l ≠ [],
          l.head hne = v₀ ∧ l.getLast hne = z ∧ l.IsChain (AugStep f₀.1 d₀.1 canDonate) := by
      intro z hz
      induction hz with
      | refl => exact ⟨[v₀], by simp, rfl, rfl, List.IsChain.singleton v₀⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hne, hh, hl, hc⟩ := ih
        refine ⟨l ++ [c], by simp, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne]; exact hh
        · exact List.getLast_append_singleton l
        · rw [List.isChain_append]
          refine ⟨hc, List.IsChain.singleton c, ?_⟩
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy; rwa [hl]
    -- Helper: transferring `+1` to `v₀` from any `z ∈ S` with `t z < rSup f₀ d₀ z` drops deficit!
    have hS_no_surplus : ∀ z ∈ S, rSup f₀.1 d₀.1 z ≤ t z := by
      intro z hz
      by_contra hgt
      push_neg at hgt
      have hv₀_ne_z : v₀ ≠ z := by intro h; subst h; omega
      have hreach_z : Reach z := (Finset.mem_filter.mp hz).2
      let Q : ℕ → Prop := fun m ↦
        ∃ l : List α, ∃ hne : l ≠ [],
          l.length = m ∧ l.head hne = v₀ ∧ l.getLast hne = z ∧
          l.IsChain (AugStep f₀.1 d₀.1 canDonate)
      have hQ_ex : ∃ m, Q m := by
        obtain ⟨l, hne, hh, hl, hc⟩ := hpath_of_reach z hreach_z
        exact ⟨l.length, l, hne, rfl, hh, hl, hc⟩
      obtain ⟨l, hne, hl_len, hh, hl, hc⟩ := Nat.find_spec hQ_ex
      have hl_ge2 : 2 ≤ l.length := by
        cases l with
        | nil => exact absurd rfl hne
        | cons a l' =>
          cases l' with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hh hl
            exact absurd (hh.symm.trans hl) hv₀_ne_z
          | cons b l'' => simp
      have hl_min : ∀ l' : List α, ∀ hne' : l' ≠ [],
          l'.head hne' = l.head hne → l'.getLast hne' = l.getLast hne →
          l'.IsChain (AugStep f₀.1 d₀.1 canDonate) → l.length ≤ l'.length := by
        intro l' hne' hh' hl' hc'
        rw [hl_len]
        exact Nat.find_min' hQ_ex ⟨l', hne', rfl, hh'.trans hh, hl'.trans hl, hc'⟩
      obtain ⟨f', d', hsup_v₀, hsup_z, hsup_oth⟩ :=
        exists_chain_transfer l.length f₀ d₀ l hne rfl hl_ge2 hc hl_min
      rw [hh] at hsup_v₀ hsup_oth
      rw [hl] at hsup_z hsup_oth
      apply hno_drop f' d'
      unfold rDeficit
      apply Finset.sum_lt_sum
      · intro w _
        by_cases hwv : w = v₀
        · subst hwv; omega
        · by_cases hwz : w = z
          · subst hwz; omega
          · rw [hsup_oth w hwv hwz]
      · exact ⟨v₀, Finset.mem_univ _, by omega⟩
    -- Helper: NO `z ∈ S` can have a fresh under-capacity source `r` with `canDonate r z ∧ d₀ r z = false ∧ dCard d₀ r < cap r`!
    have hS_no_fresh : ∀ z ∈ S, ∀ r : ι, canDonate r z → d₀.1 r z = false →
        dCard d₀.1 r = cap r := by
      intro z hz r hcan hdz
      have hle_cap : dCard d₀.1 r ≤ cap r := d₀.2.2 r
      by_contra hne_cap
      have hlt_cap : dCard d₀.1 r < cap r := lt_of_le_of_ne hle_cap hne_cap
      -- Pick a SHORTEST path from `v₀` to ANY vertex `z'` admitting a fresh donation from SOME `r'`!
      let Fresh : α → Prop := fun w ↦
        ∃ r' : ι, canDonate r' w ∧ d₀.1 r' w = false ∧ dCard d₀.1 r' < cap r'
      let Q : ℕ → Prop := fun m ↦
        ∃ l : List α, ∃ hne : l ≠ [],
          l.length = m ∧ l.head hne = v₀ ∧ Fresh (l.getLast hne) ∧
          l.IsChain (AugStep f₀.1 d₀.1 canDonate)
      have hQ_ex : ∃ m, Q m := by
        obtain ⟨l, hne, hh, hl, hc⟩ := hpath_of_reach z (Finset.mem_filter.mp hz).2
        exact ⟨l.length, l, hne, rfl, hh, hl ▸ ⟨r, hcan, hdz, hlt_cap⟩, hc⟩
      obtain ⟨l, hne, hl_len, hh, ⟨r', hcan', hdz', hlt'⟩, hc⟩ := Nat.find_spec hQ_ex
      let z' := l.getLast hne
      let hadd := addDon d₀ r' z' hcan' hdz' hlt'
      by_cases hl1 : l.length = 1
      · cases l with
        | nil => exact absurd rfl hne
        | cons a l' =>
          cases l' with
          | nil =>
            have hz'v : z' = v₀ := by
              change [a].getLast hne = v₀
              simpa [List.head_cons] using hh
            apply hno_drop f₀ hadd
            unfold rDeficit
            apply Finset.sum_lt_sum
            · intro w _
              by_cases hw : w = z'
              · rw [hw]; have h := (dIn_addDon d₀ r' z' hcan' hdz' hlt').1; unfold rSup hadd; omega
              · have h := (dIn_addDon d₀ r' z' hcan' hdz' hlt').2 w hw; unfold rSup hadd; rw [h]
            · refine ⟨z', Finset.mem_univ _, ?_⟩
              have h := (dIn_addDon d₀ r' z' hcan' hdz' hlt').1
              have hlt_z' : rSup f₀.1 d₀.1 z' < t z' := by rwa [hz'v]
              unfold rSup at hlt_z'
              unfold rSup hadd
              omega
          | cons _ _ => simp at hl1
      · -- `l.length ≥ 2`: every vertex strictly before the end of `l` is NOT `Fresh`,
        -- so NO step in `l` can use source `r'`! Hence `l` stays valid under `(f₀, hadd)`!
        have hl_ge2 : 2 ≤ l.length := by
          cases l with
          | nil => exact absurd rfl hne
          | cons _ l' => cases l' with | nil => simp at hl1 | cons _ _ => simp
        have hno_prefix_r' : ∀ x, x ∈ l.dropLast → ¬ (canDonate r' x ∧ d₀.1 r' x = false) := by
          intro x hx ⟨hc_x, hd_x⟩
          -- `x` appears in `l.dropLast`, giving a strictly shorter path to `x` which is `Fresh`!
          have hl_eq : l = l.dropLast ++ [z'] := (List.dropLast_append_getLast hne).symm
          obtain ⟨l₁, l₂, hdl⟩ := List.append_of_mem hx
          have hl₁_ne : (l₁ ++ [x]) ≠ [] := by simp
          have hpref_eq : l = (l₁ ++ [x]) ++ (l₂ ++ [z']) := by
            rw [hl_eq, hdl]; simp [List.append_assoc]
          have hpref_chain : (l₁ ++ [x]).IsChain (AugStep f₀.1 d₀.1 canDonate) := by
            rw [hpref_eq] at hc
            exact (List.isChain_append.mp hc).1
          have hpref_head : (l₁ ++ [x]).head hl₁_ne = v₀ := by
            have h := congrArg List.head? hpref_eq
            rw [List.head?_eq_some_head hne, List.head?_append_of_ne_nil _ hl₁_ne,
              List.head?_eq_some_head hl₁_ne] at h
            exact (Option.some.inj h).symm.trans hh
          have hpref_last : (l₁ ++ [x]).getLast hl₁_ne = x := List.getLast_append_singleton l₁
          have hpref_fresh : Fresh ((l₁ ++ [x]).getLast hl₁_ne) := by
            rw [hpref_last]; exact ⟨r', hc_x, hd_x, hlt'⟩
          have hle : Nat.find hQ_ex ≤ (l₁ ++ [x]).length := Nat.find_min' hQ_ex
            ⟨l₁ ++ [x], hl₁_ne, rfl, hpref_head, hpref_fresh, hpref_chain⟩
          have hlen_eq : l.length = (l₁ ++ [x]).length + (l₂ ++ [z']).length := by
            rw [hpref_eq, List.length_append]
          have hlen2 : 1 ≤ (l₂ ++ [z']).length := by simp
          omega
        -- Therefore `l` is STILL a valid `AugStep f₀ hadd` chain!
        have hc_add : l.IsChain (AugStep f₀.1 hadd.1 canDonate) := by
          have hstep_pres : ∀ a b, a ∈ l.dropLast →
              AugStep f₀.1 d₀.1 canDonate a b → AugStep f₀.1 hadd.1 canDonate a b := by
            intro a b ha hab
            rcases hab with hba | ⟨r'', hcan'', hda'', hdb''⟩
            · left; exact hba
            · right
              have hr''ne : r'' ≠ r' := by
                intro heq; subst heq; exact hno_prefix_r' a ha ⟨hcan'', hda''⟩
              refine ⟨r'', hcan'', ?_, ?_⟩
              · simp [hadd, addDon, hr''ne, hda'']
              · simp [hadd, addDon, hr''ne, hdb'']
          have hwalk : ∀ (xs : List α),
              xs.IsChain (AugStep f₀.1 d₀.1 canDonate) →
              (∀ a ∈ xs.dropLast, a ∈ l.dropLast) →
              xs.IsChain (AugStep f₀.1 hadd.1 canDonate) := by
            intro xs hxc hsub
            induction hxc with
            | nil => exact List.IsChain.nil
            | singleton a => exact List.IsChain.singleton a
            | @cons_cons a b ys hab _ ih_w =>
              refine List.isChain_cons_cons.mpr ⟨hstep_pres a b (hsub a (by simp)) hab, ?_⟩
              exact ih_w (fun x hx ↦ hsub x (by simp [hx]))
          exact hwalk l hc (fun _ h ↦ h)
        -- Take a shortest `AugStep f₀ hadd` path from `v₀` to `z'` and transfer `+1`!
        have hv₀_ne_z' : v₀ ≠ z' := by
          intro heq
          have hle := Nat.find_min' hQ_ex
            ⟨[v₀], by simp, rfl, rfl, by simp [heq]; exact ⟨r', hcan', hdz', hlt'⟩,
              List.IsChain.singleton v₀⟩
          simp only [List.length_singleton] at hle
          omega
        let Q₂ : ℕ → Prop := fun m ↦
          ∃ l₂ : List α, ∃ hne₂ : l₂ ≠ [],
            l₂.length = m ∧ l₂.head hne₂ = v₀ ∧ l₂.getLast hne₂ = z' ∧
            l₂.IsChain (AugStep f₀.1 hadd.1 canDonate)
        have hQ₂_ex : ∃ m, Q₂ m := ⟨l.length, l, hne, rfl, hh, rfl, hc_add⟩
        obtain ⟨l₂, hne₂, hl₂_len, hh₂, hl₂, hc₂⟩ := Nat.find_spec hQ₂_ex
        have hl₂_ge2 : 2 ≤ l₂.length := by
          cases l₂ with
          | nil => exact absurd rfl hne₂
          | cons a l₂' =>
            cases l₂' with
            | nil =>
              simp only [List.head_cons, List.getLast_singleton] at hh₂ hl₂
              exact absurd (hh₂.symm.trans hl₂) hv₀_ne_z'
            | cons _ _ => simp
        have hl₂_min : ∀ l' : List α, ∀ hne' : l' ≠ [],
            l'.head hne' = l₂.head hne₂ → l'.getLast hne' = l₂.getLast hne₂ →
            l'.IsChain (AugStep f₀.1 hadd.1 canDonate) → l₂.length ≤ l'.length := by
          intro l' hne' hh' hl' hc'
          rw [hl₂_len]
          exact Nat.find_min' hQ₂_ex ⟨l', hne', rfl, hh'.trans hh₂, hl'.trans hl₂, hc'⟩
        obtain ⟨f', d', hsup_v₀, hsup_z', hsup_oth⟩ :=
          exists_chain_transfer l₂.length f₀ hadd l₂ hne₂ rfl hl₂_ge2 hc₂ hl₂_min
        rw [hh₂] at hsup_v₀ hsup_oth
        rw [hl₂] at hsup_z' hsup_oth
        have hadd_v₀ : rSup f₀.1 hadd.1 v₀ = rSup f₀.1 d₀.1 v₀ := by
          unfold rSup; rw [(dIn_addDon d₀ r' z' hcan' hdz' hlt').2 v₀ hv₀_ne_z']
        have hadd_z' : rSup f₀.1 hadd.1 z' = rSup f₀.1 d₀.1 z' + 1 := by
          unfold rSup; rw [(dIn_addDon d₀ r' z' hcan' hdz' hlt').1]; omega
        apply hno_drop f' d'
        unfold rDeficit
        apply Finset.sum_lt_sum
        · intro w _
          by_cases hwv : w = v₀
          · subst hwv; omega
          · by_cases hwz : w = z'
            · subst hwz; omega
            · rw [hsup_oth w hwv hwz]
              unfold rSup; rw [(dIn_addDon d₀ r' z' hcan' hdz' hlt').2 w hwz]
        · exact ⟨v₀, Finset.mem_univ _, by omega⟩
    -- Now count supply on `S` and contradict `hcut S`!
    -- (1) `touchEdges H S = ∑ x ∈ S, rOut f₀ x`.
    have htouch_eq : touchEdges H S = ∑ x ∈ S, rOut f₀.1 x := by
      let A : Finset (α × α) := (S ×ˢ Finset.univ).filter fun p ↦ f₀.1 p.1 p.2 = true
      have hA_card : A.card = ∑ x ∈ S, rOut f₀.1 x := by
        have h1 : A = S.biUnion fun x ↦ (Finset.univ.filter fun y ↦ f₀.1 x y = true).map
            ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩ := by
          ext ⟨x, y⟩
          simp [A]
        rw [h1, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_map]; rfl
        · intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
          obtain ⟨_, _, rfl, _⟩ := h1
          obtain ⟨_, _, hx, _⟩ := h2
          exact hne hx.symm
      rw [← hA_card, touchEdges]
      symm
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨f₀.2.1 u v hp.2, u, hp.1, by simp⟩
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · have := f₀.2.2.1 u₁ v₁ h1.2
          rw [h2.2] at this
          exact Bool.noConfusion this
      · intro e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases he with ⟨hadj, v, hvS, hve⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := hadj
          have hmem : v = a ∨ v = b := Sym2.mem_iff.mp hve
          rcases f₀.2.2.2 a b hab with hfab | hfba
          · by_cases haS : a ∈ S
            · exact ⟨(a, b), by simp [A, haS, hfab], rfl⟩
            · exfalso
              have hbS : b ∈ S := by rcases hmem with rfl | rfl; exact absurd hvS haS; exact hvS
              exact haS (hS_closed b hbS a (Or.inl hfab))
          · by_cases hbS : b ∈ S
            · exact ⟨(b, a), by simp [A, hbS, hfba], Sym2.eq_swap⟩
            · exfalso
              have haS : a ∈ S := by rcases hmem with rfl | rfl; exact hvS; exact absurd hvS hbS
              exact hbS (hS_closed a haS b (Or.inl hfba))
    -- (2) For each source `r`, `min (cap r) (S.filter (canDonate r)).card ≤ (S.filter (d₀ r · = true)).card`.
    have hdon_le : ∀ r : ι,
        min (cap r) (S.filter fun x ↦ canDonate r x).card ≤
          (S.filter fun x ↦ d₀.1 r x = true).card := by
      intro r
      by_cases hall : ∀ x ∈ S, canDonate r x → d₀.1 r x = true
      · apply le_trans (min_le_right _ _)
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hall x hx.1 hx.2⟩
      · push_neg at hall
        obtain ⟨x₀, hx₀S, hcan₀, hdx₀⟩ := hall
        have hdx₀f : d₀.1 r x₀ = false := Bool.eq_false_iff.mpr hdx₀
        have hfull : dCard d₀.1 r = cap r := hS_no_fresh x₀ hx₀S r hcan₀ hdx₀f
        apply le_trans (min_le_left _ _)
        rw [← hfull, dCard]
        refine Finset.card_le_card fun y hy ↦ ?_
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hS_closed x₀ hx₀S y (Or.inr ⟨r, hcan₀, hdx₀f, hy.2⟩), hy.2⟩
    -- (3) Sum over `S` to get contradiction with `hcut S`!
    have hdon_sum : ∑ r : ι, (S.filter fun x ↦ d₀.1 r x = true).card = ∑ x ∈ S, dIn d₀.1 x := by
      simp only [dIn, Finset.card_filter]
      rw [Finset.sum_comm]
    have hsup_lt : ∑ x ∈ S, rSup f₀.1 d₀.1 x < ∑ x ∈ S, t x := by
      apply Finset.sum_lt_sum
      · intro x hx; exact hS_no_surplus x hx
      · exact ⟨v₀, hv₀_S, hv₀⟩
    have hcutS := hcut S
    have hsum_don : ∑ r : ι, min (cap r) (S.filter fun x ↦ canDonate r x).card ≤
        ∑ x ∈ S, dIn d₀.1 x := by
      rw [← hdon_sum]
      exact Finset.sum_le_sum fun r _ ↦ hdon_le r
    have hsplit : ∑ x ∈ S, rSup f₀.1 d₀.1 x = (∑ x ∈ S, rOut f₀.1 x) + ∑ x ∈ S, dIn d₀.1 x := by
      simp only [rSup, Finset.sum_add_distrib]
    omega
  exact ⟨f₀.1, d₀.1, f₀.2.1, f₀.2.2.1, f₀.2.2.2, d₀.2.1, d₀.2.2, hsat⟩

end RelaxedOrientationCore

section RelaxedObstruction

variable {α : Type*} [Fintype α]

private theorem fin3_invol_fixed_ro :
    ∀ σ : Fin 3 → Fin 3, (∀ r, σ (σ r) = r) → ∃ r, σ r = r := by
  decide

private lemma fin3_add1_ne_add2_ro (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private lemma fin3_add2_add1_ro (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private lemma fin3_add1_add2_ro (r : Fin 3) : r + 1 + 2 = r := by revert r; decide
private lemma fin3_add2_add2_ro (r : Fin 3) : r + 2 + 2 = r + 1 := by revert r; decide
private lemma fin3_ne_add1_ro (r : Fin 3) : r ≠ r + 1 := by revert r; decide
private lemma fin3_ne_add2_ro (r : Fin 3) : r ≠ r + 2 := by revert r; decide
private lemma fin3_cases_ro (r s : Fin 3) : s = r ∨ s = r + 1 ∨ s = r + 2 := by revert r s; decide

/-- **Relaxed Obstruction Lemma (Relaxed Lemma O).**
Generalizes `not_isKStable_of_party` by allowing pads `x` to rank a party vertex `b r` at `≤ k`,
provided `b r` ranks `x` at `≥ rank (b r) (b (r + 2)) + k`. No matching is `k`-stable. -/
theorem not_isKStable_of_party_relaxed (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (b : Fin 3 → α) (hb : Function.Injective b) (pad : α → Prop) (mate : α → α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r, y = b r ∧ rank (b r) (b (r + 2)) + k ≤ rank (b r) x))
    (μ : Matching α) : ¬ IsKStable G rank k μ := by
  classical
  rintro ⟨hacc, hnb⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.property
  have hbb2 : ∀ r : Fin 3, G.Adj (b r) (b (r + 2)) := fun r ↦ by
    have := (hbb (r + 2)).symm; rwa [fin3_add2_add1_ro] at this
  -- Step 1: at least one party vertex is matched to a pad.
  have step1 : ∃ r, pad (μ.val (b r)) := by
    by_contra hno
    have hcl : ∀ r, ∃ s, μ.val (b r) = b s := by
      intro r
      rcases hacc (b r) with h | h
      · exact ⟨r, h⟩
      · rcases hbn r _ h with ⟨s, hs⟩ | hp
        · exact ⟨s, hs⟩
        · exact absurd ⟨r, hp⟩ hno
    choose σ hσ using hcl
    have hσσ : ∀ r, σ (σ r) = r := fun r ↦ hb (by rw [← hσ (σ r), ← hσ r, hinv])
    obtain ⟨r, hr⟩ := fin3_invol_fixed_ro σ hσσ
    have hfix : μ.val (b r) = b r := by rw [hσ r, hr]
    have hne : μ.val (b (r + 2)) ≠ b r := fun h ↦
      (fin3_ne_add2_ro r).symm (hb (by rw [← hinv (b (r + 2)), h, hfix]))
    have h1 := hb1 (r + 2); have h2 := hb2 (r + 2)
    rw [fin3_add2_add1_ro, fin3_add2_add2_ro] at h1
    rw [fin3_add2_add2_ro] at h2
    have hc : rank (b (r + 2)) (b r) + k ≤ rank (b (r + 2)) (μ.val (b (r + 2))) := by
      rcases fin3_cases_ro r (σ (r + 2)) with hs | hs | hs
      · exact absurd (by rw [hσ, hs]) hne
      · rw [hσ, hs]; exact h1
      · rw [hσ, hs]; omega
    exact hnb _ _ ⟨(hbb2 r).symm, hne, hc, by rw [hfix]; exact hb2 r⟩
  -- Step 2: counting on `W`, `H = H_P ∪ H_B`, `B_bad`, `B_good`.
  let W : Finset α := Finset.univ.filter fun x ↦ pad x ∧ μ.val x ≠ mate x
  let H : Finset α := W.filter fun x ↦ rank x (μ.val x) ≤ k
  let HP : Finset α := H.filter fun x ↦ pad (μ.val x)
  let Bbad : Finset (Fin 3) := Finset.univ.filter fun r ↦ μ.val (b r) ∈ H
  let Bgood : Finset (Fin 3) := Finset.univ.filter fun r ↦ pad (μ.val (b r)) ∧ μ.val (b r) ∉ H
  have hHW : H ⊆ W := Finset.filter_subset _ _
  have hHPH : HP ⊆ H := Finset.filter_subset _ _
  -- (a) `W` is closed under `mate`, and of two mates in `W`, one is in `H`, so `W.card ≤ 2 * H.card`.
  have ha : ∀ x ∈ W, mate x ∈ W := by
    intro x hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hpm, hmm, -, -⟩ := hm x hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm, fun h ↦ hne ?_⟩
    rw [hmm] at h
    have h' : μ.val (μ.val (mate x)) = μ.val x := by rw [h]
    rw [hinv] at h'; exact h'.symm
  have hbk : ∀ x ∈ W, x ∈ H ∨ mate x ∈ H := by
    intro x hx
    by_contra hcon; push_neg at hcon
    obtain ⟨hxH, hmH⟩ := hcon
    have hmx := ha x hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hpm, hmm, hadj, hr1⟩ := hm x hp
    obtain ⟨-, -, -, hr2⟩ := hm (mate x) hpm
    rw [hmm] at hr2
    have h1 : k < rank x (μ.val x) := by
      by_contra h; exact hxH (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    have h2 : k < rank (mate x) (μ.val (mate x)) := by
      by_contra h; exact hmH (Finset.mem_filter.mpr ⟨hmx, not_lt.mp h⟩)
    exact hnb x (mate x) ⟨hadj, hne, by omega, by omega⟩
  have hcard1 : W.card ≤ 2 * H.card := by
    have hsub : W ⊆ H ∪ H.image mate := by
      intro x hx
      rcases hbk x hx with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨mate x, h, (hm x (Finset.mem_filter.mp hx).2.1).2.1⟩)
    calc W.card ≤ (H ∪ H.image mate).card := Finset.card_le_card hsub
      _ ≤ H.card + (H.image mate).card := Finset.card_union_le _ _
      _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * H.card := by omega
  -- Helper: every `x ∈ H` satisfies `hlow x (μ x)`.
  have hH_low : ∀ x ∈ H,
      (pad (μ.val x) ∧ k < rank (μ.val x) x) ∨
      (∃ r, μ.val x = b r ∧ rank (b r) (b (r + 2)) + k ≤ rank (b r) x) := by
    intro x hx
    obtain ⟨hxW, hrk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hxW).2
    have hnx : μ.val x ≠ x := fun h ↦ absurd (hself x hp) (not_lt.mpr (by rwa [h] at hrk))
    exact hlow x (μ.val x) hp ((hacc x).resolve_left hnx) hne hrk
  -- (b) Every `x ∈ H \ HP` has `μ x = b r` for some `r ∈ Bbad`, so `H.card = HP.card + Bbad.card`.
  have hH_split : H.card = HP.card + Bbad.card := by
    have hHB_eq : H \ HP = Bbad.image (fun r ↦ μ.val (b r)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, HP, Bbad, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hxH, hnot⟩
        have hnp : ¬ pad (μ.val x) := fun hp ↦ hnot ⟨hxH, hp⟩
        rcases hH_low x hxH with ⟨hp, _⟩ | ⟨r, hr, _⟩
        · exact absurd hp hnp
        · refine ⟨r, ?_, by rw [← hr, hinv]⟩
          rwa [← hr, hinv]
      · rintro ⟨r, hrH, hreq⟩
        rw [← hreq]
        refine ⟨hrH, fun h ↦ ?_⟩
        have hp := h.2
        rw [hinv] at hp
        exact hpb (b r) r hp rfl
    have hcard_sdiff : (H \ HP).card + HP.card = H.card := Finset.card_sdiff_add_card_eq_card hHPH
    have hcard_img : (H \ HP).card = Bbad.card := by
      rw [hHB_eq]
      exact Finset.card_image_of_injective Bbad (μ.val.injective.comp hb)
    omega
  -- (c) For every `x ∈ HP`, `μ x ∈ W \ H`.
  have hHP_map : ∀ x ∈ HP, μ.val x ∈ W ∧ μ.val x ∉ H := by
    intro x hx
    obtain ⟨hxH, hpy⟩ := Finset.mem_filter.mp hx
    have hky : k < rank (μ.val x) x := by
      rcases hH_low x hxH with ⟨_, h⟩ | ⟨r, hr, _⟩
      · exact h
      · exact absurd hr (hpb _ r hpy)
    have hne : μ.val x ≠ mate x := (Finset.mem_filter.mp (hHW hxH)).2.2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy, fun h ↦ hne ?_⟩, fun h ↦ ?_⟩
    · rw [hinv] at h
      have hm2 := (hm _ hpy).2.1
      rw [← h] at hm2; exact hm2.symm
    · have := (Finset.mem_filter.mp h).2
      rw [hinv] at this; omega
  -- (d) Key party inequality: `Bbad.card + 1 ≤ Bgood.card`!
  have hB_ineq : Bbad.card + 1 ≤ Bgood.card := by
    by_cases hemp : Bbad = ∅
    · rw [hemp, Finset.card_empty]
      obtain ⟨r₀, hr₀⟩ := step1
      have hr₀_not_bad : r₀ ∉ Bbad := by rw [hemp]; exact Finset.notMem_empty r₀
      have hr₀_good : r₀ ∈ Bgood := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hr₀, fun h ↦ hr₀_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      exact Finset.card_pos.mpr ⟨r₀, hr₀_good⟩
    · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hr₀H : μ.val (b r₀) ∈ H := (Finset.mem_filter.mp hr₀).2
      have hbr₀_rk : rank (b r₀) (b (r₀ + 2)) + k ≤ rank (b r₀) (μ.val (b r₀)) := by
        rcases hH_low _ hr₀H with ⟨hp, _⟩ | ⟨s, hs, hrk⟩
        · rw [hinv] at hp; exact absurd rfl (hpb (b r₀) r₀ hp)
        · rw [hinv] at hs
          have hsr : s = r₀ := (hb hs).symm
          subst hsr; exact hrk
      have hbr₀_pad : pad (μ.val (b r₀)) := (Finset.mem_filter.mp (hHW hr₀H)).2.1
      -- First prove `r₀ + 2 ∈ Bgood` (and `r₀ + 2 ∉ Bbad`).
      have hr2_lt : rank (b (r₀ + 2)) (μ.val (b (r₀ + 2))) < rank (b (r₀ + 2)) (b r₀) + k := by
        by_contra hge; push_neg at hge
        have hne : μ.val (b (r₀ + 2)) ≠ b r₀ := fun h ↦ by
          have : μ.val (b r₀) = b (r₀ + 2) := by rw [← h, hinv]
          exact hpb _ (r₀ + 2) hbr₀_pad this
        exact hnb (b (r₀ + 2)) (b r₀) ⟨(hbb2 r₀).symm, hne, hge, hbr₀_rk⟩
      have hr2_pad : pad (μ.val (b (r₀ + 2))) := by
        rcases hacc (b (r₀ + 2)) with hself2 | hadj2
        · exfalso
          have h1 := hb1 (r₀ + 2); have h2 := hb2 (r₀ + 2)
          rw [fin3_add2_add1_ro, fin3_add2_add2_ro] at h1
          rw [fin3_add2_add2_ro] at h2
          rw [hself2] at hr2_lt; omega
        · rcases hbn (r₀ + 2) _ hadj2 with ⟨s, hs⟩ | hp
          · exfalso
            rcases fin3_cases_ro r₀ s with hsr | hsr | hsr
            · rw [hsr] at hs
              have : μ.val (b r₀) = b (r₀ + 2) := by rw [← hs, hinv]
              exact hpb _ (r₀ + 2) hbr₀_pad this
            · rw [hsr] at hs
              have h1 := hb1 (r₀ + 2)
              rw [fin3_add2_add1_ro, fin3_add2_add2_ro] at h1
              rw [hs] at hr2_lt; omega
            · rw [hsr] at hs
              exact G.ne_of_adj hadj2 hs.symm
          · exact hp
      have hr2_not_bad : r₀ + 2 ∉ Bbad := by
        intro hmem
        have hH2 : μ.val (b (r₀ + 2)) ∈ H := (Finset.mem_filter.mp hmem).2
        rcases hH_low _ hH2 with ⟨hp, _⟩ | ⟨s, hs, hrk⟩
        · rw [hinv] at hp; exact hpb _ (r₀ + 2) hp rfl
        · rw [hinv] at hs
          have hsr : s = r₀ + 2 := (hb hs).symm
          subst hsr
          have h1 := hb1 (r₀ + 2)
          rw [fin3_add2_add1_ro, fin3_add2_add2_ro] at h1
          rw [fin3_add2_add2_ro] at hrk
          omega
      have hr2_good : r₀ + 2 ∈ Bgood := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hr2_pad, fun h ↦ hr2_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      -- Next prove `r₀ + 1 ∈ Bgood` (and `r₀ + 1 ∉ Bbad`).
      have hr1_lt : rank (b (r₀ + 1)) (μ.val (b (r₀ + 1))) < rank (b (r₀ + 1)) (b r₀) + k := by
        by_contra hge; push_neg at hge
        have hne : μ.val (b r₀) ≠ b (r₀ + 1) := fun h ↦ hpb _ (r₀ + 1) hbr₀_pad h
        have h1 := hb1 r₀
        exact hnb (b r₀) (b (r₀ + 1)) ⟨hbb r₀, hne, by omega, hge⟩
      have hr1_pad : pad (μ.val (b (r₀ + 1))) := by
        rcases hacc (b (r₀ + 1)) with hself1 | hadj1
        · exfalso
          have h2 := hb2 (r₀ + 1); rw [fin3_add1_add2_ro] at h2
          rw [hself1] at hr1_lt; omega
        · rcases hbn (r₀ + 1) _ hadj1 with ⟨s, hs⟩ | hp
          · exfalso
            rcases fin3_cases_ro r₀ s with hsr | hsr | hsr
            · rw [hsr] at hs
              have : μ.val (b r₀) = b (r₀ + 1) := by rw [← hs, hinv]
              exact hpb _ (r₀ + 1) hbr₀_pad this
            · rw [hsr] at hs
              exact G.ne_of_adj hadj1 hs.symm
            · rw [hsr] at hs
              have : μ.val (b (r₀ + 2)) = b (r₀ + 1) := by rw [← hs, hinv]
              exact hpb _ (r₀ + 1) hr2_pad this
          · exact hp
      have hr1_not_bad : r₀ + 1 ∉ Bbad := by
        intro hmem
        have hH1 : μ.val (b (r₀ + 1)) ∈ H := (Finset.mem_filter.mp hmem).2
        rcases hH_low _ hH1 with ⟨hp, _⟩ | ⟨s, hs, hrk⟩
        · rw [hinv] at hp; exact hpb _ (r₀ + 1) hp rfl
        · rw [hinv] at hs
          have hsr : s = r₀ + 1 := (hb hs).symm
          subst hsr
          rw [fin3_add1_add2_ro] at hrk
          omega
      have hr1_good : r₀ + 1 ∈ Bgood := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hr1_pad, fun h ↦ hr1_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      have hBbad_sub : Bbad ⊆ {r₀} := by
        intro s hs
        rw [Finset.mem_singleton]
        rcases fin3_cases_ro r₀ s with rfl | rfl | rfl
        · rfl
        · exact absurd hs hr1_not_bad
        · exact absurd hs hr2_not_bad
      have hBbad_le1 : Bbad.card ≤ 1 := (Finset.card_le_card hBbad_sub).trans (by simp)
      have hBgood_ge2 : 2 ≤ Bgood.card := by
        have hsub : ({r₀ + 1, r₀ + 2} : Finset (Fin 3)) ⊆ Bgood := by
          intro s hs; rw [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl; exact hr1_good; exact hr2_good
        have hpair : ({r₀ + 1, r₀ + 2} : Finset (Fin 3)).card = 2 :=
          Finset.card_pair (fin3_add1_ne_add2_ro r₀)
        exact hpair ▸ Finset.card_le_card hsub
      omega
  -- (e) `H`, `HP.image μ`, and `Bgood.image (fun r ↦ μ (b r))` are pairwise disjoint subsets of `W`!
  let I₁ : Finset α := HP.image fun x ↦ μ.val x
  let I₂ : Finset α := Bgood.image fun r ↦ μ.val (b r)
  have hI₁_sub : I₁ ⊆ W := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hHP_map x hx).1
  have hI₂_sub : I₂ ⊆ W := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp hr).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, fun h ↦ ?_⟩
    have hm1 := (hm _ hp).1
    rw [← h, hinv] at hm1
    exact hpb (b r) r hm1 rfl
  have hd_HI₁ : Disjoint H I₁ := by
    rw [Finset.disjoint_left]
    intro y hyH hyI₁
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyI₁
    exact (hHP_map x hx).2 hyH
  have hd_HI₂ : Disjoint H I₂ := by
    rw [Finset.disjoint_left]
    intro y hyH hyI₂
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hyI₂
    exact (Finset.mem_filter.mp hr).2.2 hyH
  have hd_I₁I₂ : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨r, _, hreq⟩ := Finset.mem_image.mp hy2
    have hxb : x = b r := μ.val.injective hreq.symm
    exact hpb x r (Finset.mem_filter.mp (hHW (hHPH hx))).2.1 hxb
  have hcard2 : H.card + HP.card + Bgood.card ≤ W.card := by
    have hsub : H ∪ I₁ ∪ I₂ ⊆ W :=
      Finset.union_subset (Finset.union_subset hHW hI₁_sub) hI₂_sub
    have h1 : (H ∪ I₁ ∪ I₂).card = H.card + I₁.card + I₂.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_HI₂, hd_I₁I₂⟩),
        Finset.card_union_of_disjoint hd_HI₁]
    have h2 : I₁.card = HP.card := Finset.card_image_of_injective HP μ.val.injective
    have h3 : I₂.card = Bgood.card := Finset.card_image_of_injective Bgood (μ.val.injective.comp hb)
    have hle := Finset.card_le_card hsub
    omega
  omega

omit [Fintype α] in
/-- Five-block strict ranking on a finite set `N = B₁ ⊔ B₂ ⊔ B₃ ⊔ B₄ ⊔ B₅`. -/
private lemma exists_fiveBlock_ranking [DecidableEq α] {N B₁ B₂ B₃ B₄ B₅ : Finset α}
    (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃) (h14 : Disjoint B₁ B₄) (h15 : Disjoint B₁ B₅)
    (h23 : Disjoint B₂ B₃) (h24 : Disjoint B₂ B₄) (h25 : Disjoint B₂ B₅)
    (h34 : Disjoint B₃ B₄) (h35 : Disjoint B₃ B₅) (h45 : Disjoint B₄ B₅)
    (hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ = N) :
    ∃ r : α → ℕ,
      (∀ x ∈ N, 1 ≤ r x ∧ r x ≤ N.card) ∧
      (∀ x ∉ N, r x = N.card + 1) ∧
      (∀ x ∈ N, ∀ y ∈ N, r x = r y → x = y) ∧
      (∀ x ∈ B₁, 1 ≤ r x ∧ r x ≤ B₁.card) ∧
      (∀ x ∈ B₂, B₁.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card) ∧
      (∀ x ∈ B₃, B₁.card + B₂.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card + B₃.card) ∧
      (∀ x ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r x ∧
                 r x ≤ B₁.card + B₂.card + B₃.card + B₄.card) ∧
      (∀ x ∈ B₅, B₁.card + B₂.card + B₃.card + B₄.card + 1 ≤ r x ∧ r x ≤ N.card) := by
  classical
  let e₁ : B₁ ≃ Fin B₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
  let e₂ : B₂ ≃ Fin B₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
  let e₃ : B₃ ≃ Fin B₃.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₃)
  let e₄ : B₄ ≃ Fin B₄.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₄)
  let e₅ : B₅ ≃ Fin B₅.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₅)
  have hcard : B₁.card + B₂.card + B₃.card + B₄.card + B₅.card = N.card := by
    rw [← hun,
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨h15, h25⟩, h35⟩, h45⟩),
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  let r : α → ℕ := fun x ↦
    if h1 : x ∈ B₁ then (e₁ ⟨x, h1⟩).val + 1
    else if h2 : x ∈ B₂ then B₁.card + (e₂ ⟨x, h2⟩).val + 1
    else if h3 : x ∈ B₃ then B₁.card + B₂.card + (e₃ ⟨x, h3⟩).val + 1
    else if h4 : x ∈ B₄ then B₁.card + B₂.card + B₃.card + (e₄ ⟨x, h4⟩).val + 1
    else if h5 : x ∈ B₅ then B₁.card + B₂.card + B₃.card + B₄.card + (e₅ ⟨x, h5⟩).val + 1
    else N.card + 1
  have hr1 : ∀ x ∈ B₁, 1 ≤ r x ∧ r x ≤ B₁.card := fun x hx ↦ by
    simp only [r, dif_pos hx]; have := (e₁ ⟨x, hx⟩).isLt; omega
  have hr2 : ∀ x ∈ B₂, B₁.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h12 hx
    simp only [r, dif_neg h1, dif_pos hx]; have := (e₂ ⟨x, hx⟩).isLt; omega
  have hr3 : ∀ x ∈ B₃, B₁.card + B₂.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card + B₃.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h13 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h23 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_pos hx]; have := (e₃ ⟨x, hx⟩).isLt; omega
  have hr4 : ∀ x ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r x ∧
      r x ≤ B₁.card + B₂.card + B₃.card + B₄.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h14 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h24 hx
    have h3 : x ∉ B₃ := Finset.disjoint_right.mp h34 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos hx]; have := (e₄ ⟨x, hx⟩).isLt; omega
  have hr5 : ∀ x ∈ B₅, B₁.card + B₂.card + B₃.card + B₄.card + 1 ≤ r x ∧ r x ≤ N.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h15 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h25 hx
    have h3 : x ∉ B₃ := Finset.disjoint_right.mp h35 hx
    have h4 : x ∉ B₄ := Finset.disjoint_right.mp h45 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos hx]
    have := (e₅ ⟨x, hx⟩).isLt; omega
  refine ⟨r, ?_, ?_, ?_, hr1, hr2, hr3, hr4, hr5⟩
  · intro x hx
    rw [← hun] at hx
    simp only [Finset.mem_union] at hx
    rcases hx with (((h1 | h2) | h3) | h4) | h5
    · have := hr1 x h1; omega
    · have := hr2 x h2; omega
    · have := hr3 x h3; omega
    · have := hr4 x h4; omega
    · have := hr5 x h5; omega
  · intro x hx
    rw [← hun] at hx
    simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5]
  · intro x hx y hy hxy
    rw [← hun] at hx hy
    simp only [Finset.mem_union] at hx hy
    rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5 <;>
    rcases hy with (((hy1 | hy2) | hy3) | hy4) | hy5
    · simp only [r, dif_pos hx1, dif_pos hy1] at hxy
      have hv : (e₁ ⟨x, hx1⟩).val = (e₁ ⟨y, hy1⟩).val := by omega
      exact congrArg Subtype.val (e₁.injective (Fin.ext hv))
    · have := hr1 x hx1; have := hr2 y hy2; omega
    · have := hr1 x hx1; have := hr3 y hy3; omega
    · have := hr1 x hx1; have := hr4 y hy4; omega
    · have := hr1 x hx1; have := hr5 y hy5; omega
    · have := hr2 x hx2; have := hr1 y hy1; omega
    · have h1x := Finset.disjoint_right.mp h12 hx2; have h1y := Finset.disjoint_right.mp h12 hy2
      simp only [r, dif_neg h1x, dif_pos hx2, dif_neg h1y, dif_pos hy2] at hxy
      have hv : (e₂ ⟨x, hx2⟩).val = (e₂ ⟨y, hy2⟩).val := by omega
      exact congrArg Subtype.val (e₂.injective (Fin.ext hv))
    · have := hr2 x hx2; have := hr3 y hy3; omega
    · have := hr2 x hx2; have := hr4 y hy4; omega
    · have := hr2 x hx2; have := hr5 y hy5; omega
    · have := hr3 x hx3; have := hr1 y hy1; omega
    · have := hr3 x hx3; have := hr2 y hy2; omega
    · have h1x := Finset.disjoint_right.mp h13 hx3; have h2x := Finset.disjoint_right.mp h23 hx3
      have h1y := Finset.disjoint_right.mp h13 hy3; have h2y := Finset.disjoint_right.mp h23 hy3
      simp only [r, dif_neg h1x, dif_neg h2x, dif_pos hx3, dif_neg h1y, dif_neg h2y, dif_pos hy3] at hxy
      have hv : (e₃ ⟨x, hx3⟩).val = (e₃ ⟨y, hy3⟩).val := by omega
      exact congrArg Subtype.val (e₃.injective (Fin.ext hv))
    · have := hr3 x hx3; have := hr4 y hy4; omega
    · have := hr3 x hx3; have := hr5 y hy5; omega
    · have := hr4 x hx4; have := hr1 y hy1; omega
    · have := hr4 x hx4; have := hr2 y hy2; omega
    · have := hr4 x hx4; have := hr3 y hy3; omega
    · have h1x := Finset.disjoint_right.mp h14 hx4; have h2x := Finset.disjoint_right.mp h24 hx4
      have h3x := Finset.disjoint_right.mp h34 hx4
      have h1y := Finset.disjoint_right.mp h14 hy4; have h2y := Finset.disjoint_right.mp h24 hy4
      have h3y := Finset.disjoint_right.mp h34 hy4
      simp only [r, dif_neg h1x, dif_neg h2x, dif_neg h3x, dif_pos hx4,
        dif_neg h1y, dif_neg h2y, dif_neg h3y, dif_pos hy4] at hxy
      have hv : (e₄ ⟨x, hx4⟩).val = (e₄ ⟨y, hy4⟩).val := by omega
      exact congrArg Subtype.val (e₄.injective (Fin.ext hv))
    · have := hr4 x hx4; have := hr5 y hy5; omega
    · have := hr5 x hx5; have := hr1 y hy1; omega
    · have := hr5 x hx5; have := hr2 y hy2; omega
    · have := hr5 x hx5; have := hr3 y hy3; omega
    · have := hr5 x hx5; have := hr4 y hy4; omega
    · have h1x := Finset.disjoint_right.mp h15 hx5; have h2x := Finset.disjoint_right.mp h25 hx5
      have h3x := Finset.disjoint_right.mp h35 hx5; have h4x := Finset.disjoint_right.mp h45 hx5
      have h1y := Finset.disjoint_right.mp h15 hy5; have h2y := Finset.disjoint_right.mp h25 hy5
      have h3y := Finset.disjoint_right.mp h35 hy5; have h4y := Finset.disjoint_right.mp h45 hy5
      simp only [r, dif_neg h1x, dif_neg h2x, dif_neg h3x, dif_neg h4x, dif_pos hx5,
        dif_neg h1y, dif_neg h2y, dif_neg h3y, dif_neg h4y, dif_pos hy5] at hxy
      have hv : (e₅ ⟨x, hx5⟩).val = (e₅ ⟨y, hy5⟩).val := by omega
      exact congrArg Subtype.val (e₅.injective (Fin.ext hv))


/-- **General Relaxed Triangle + Pad-Matching Cut Obstruction.**
If `G` has a triangle `b : Fin 3 → α` with `2 * k ≤ G.degree (b r)`, a perfect matching `mate` on
`P = {v | ∀ r, v ≠ b r}`, and the residual non-matching subgraph `H = G[P] \ M` together with the
donation capacities `cap r = G.degree (b r) - 2 * k` satisfies the generalized Hakimi cut condition
for target `k - 1` on `P`, then `¬ GraphBound G k`. -/
theorem not_graphBound_of_triangle_pad_matching_cut [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (b : Fin 3 → α) (hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)))
    (hb_deg : ∀ r : Fin 3, 2 * k ≤ G.degree (b r))
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hcut : ∀ S : Finset α, (∀ x ∈ S, ∀ r : Fin 3, x ≠ b r) →
      S.card * (k - 1) ≤
        touchEdges
          { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
            symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
              ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
            loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj } S +
        ∑ r : Fin 3, min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card) :
    ¬ GraphBound G k := by
  classical
  have hb_inj : Function.Injective b := by
    intro r s hrs
    by_contra hne
    have hcases : s = r + 1 ∨ r = s + 1 := by
      clear hb_adj hb_deg b hrs mate hm_pad hm_inv hm_adj hcut hk; revert r s hne; decide
    rcases hcases with rfl | rfl
    · exact G.ne_of_adj (hb_adj r) hrs
    · exact G.ne_of_adj (hb_adj s) hrs.symm
  have hb_adj2 : ∀ r : Fin 3, G.Adj (b r) (b (r + 2)) := fun r ↦ by
    have := (hb_adj (r + 2)).symm; rwa [fin3_add2_add1_ro] at this
  let isPad : α → Prop := fun x ↦ ∀ r : Fin 3, x ≠ b r
  let H : SimpleGraph α :=
    { Adj := fun x y ↦ isPad x ∧ isPad y ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  let cap : Fin 3 → ℕ := fun r ↦ G.degree (b r) - 2 * k
  let canDonate : Fin 3 → α → Prop := fun r x ↦ isPad x ∧ G.Adj (b r) x
  let tgt : α → ℕ := fun x ↦ if isPad x then k - 1 else 0
  have hcut_all : ∀ S : Finset α,
      ∑ x ∈ S, tgt x ≤ touchEdges H S + ∑ r : Fin 3, min (cap r) (S.filter fun x ↦ canDonate r x).card := by
    intro S
    let S' : Finset α := S.filter isPad
    have hsum_eq : ∑ x ∈ S, tgt x = S'.card * (k - 1) := by
      have : ∑ x ∈ S, tgt x = ∑ x ∈ S', (k - 1) := by
        exact (Finset.sum_filter isPad (fun _ ↦ k - 1)).symm
      rw [this, Finset.sum_const, smul_eq_mul]
    have htouch_mono : touchEdges H S' ≤ touchEdges H S := by
      unfold touchEdges
      refine Finset.card_le_card fun e he ↦ ?_
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨heE, v, hvS', hve⟩ := he
      exact ⟨heE, v, (Finset.mem_filter.mp hvS').1, hve⟩
    have hfilt_eq : ∀ r : Fin 3,
        (S'.filter fun x ↦ G.Adj (b r) x) = (S.filter fun x ↦ canDonate r x) := by
      intro r; ext x; simp [S', canDonate, and_assoc]
    have hcS' := hcut S' (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    rw [hsum_eq]
    calc S'.card * (k - 1)
        ≤ touchEdges H S' + ∑ r : Fin 3, min (cap r) (S'.filter fun x ↦ G.Adj (b r) x).card := hcS'
      _ ≤ touchEdges H S + ∑ r : Fin 3, min (cap r) (S.filter fun x ↦ canDonate r x).card := by
          refine Nat.add_le_add htouch_mono (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [hfilt_eq r]
  obtain ⟨dir, don, hdir_adj, hdir_asym, _, hdon_can, hdon_cap, hsup⟩ :=
    exists_relaxed_orientation_of_cut H cap canDonate tgt hcut_all
  -- Build a strict `GraphProfile G` for every vertex `u`.
  have hrank_ex : ∀ u : α, ∃ r : α → ℕ,
      (∀ w, G.Adj u w → 1 ≤ r w ∧ r w ≤ G.degree u) ∧
      (∀ w, ¬ G.Adj u w → r w = G.degree u + 1) ∧
      (∀ w₁ w₂, G.Adj u w₁ → G.Adj u w₂ → r w₁ = r w₂ → w₁ = w₂) ∧
      (∀ q : Fin 3, u = b q →
        r (b (q + 1)) = 1 ∧ r (b (q + 2)) = k + 1 ∧
        ∀ x, don q x = true → 2 * k + 1 ≤ r x) ∧
      (isPad u →
        r (mate u) = 1 ∧ k < G.degree u + 1 ∧
        ∀ w, G.Adj u w → w ≠ mate u → r w ≤ k →
          dir u w = true ∨ ∃ q : Fin 3, w = b q ∧ don q u = true) := by
    intro u
    by_cases hpu : isPad u
    · let outsH : Finset α := Finset.univ.filter fun w ↦ dir u w = true
      let outsB : Finset α := (Finset.univ.filter fun q : Fin 3 ↦ don q u = true).image b
      have hdisj_HB : Disjoint outsH outsB := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have hpw : isPad w := (hdir_adj u w (Finset.mem_filter.mp h1).2).2.1
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
        exact hpw q rfl
      let outs : Finset α := outsH ∪ outsB
      have houts_card : k - 1 ≤ outs.card := by
        have h1 : k - 1 ≤ (Finset.univ.filter fun y ↦ dir u y = true).card +
            (Finset.univ.filter fun q : Fin 3 ↦ don q u = true).card := by
          have hs := hsup u; simp only [tgt, if_pos hpu] at hs; exact hs
        rw [Finset.card_union_of_disjoint hdisj_HB,
          Finset.card_image_of_injective _ hb_inj]
        exact h1
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq houts_card
      let N := G.neighborFinset u
      let B₁ : Finset α := {mate u}
      have hB₁_sub : B₁ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G u _).mpr (hm_adj u hpu)
      have hB₂_subN : B₂ ⊆ N := by
        intro w hw
        have hwm := hB₂_sub hw
        rw [Finset.mem_union] at hwm
        rcases hwm with h1 | h2
        · exact (SimpleGraph.mem_neighborFinset G u w).mpr
            (hdir_adj u w (Finset.mem_filter.mp h1).2).2.2.1
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
          exact (SimpleGraph.mem_neighborFinset G u _).mpr
            (hdon_can q u (Finset.mem_filter.mp hq).2).2.symm
      have h12 : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_singleton.mp hw1] at hw2
        have hwm := hB₂_sub hw2
        rw [Finset.mem_union] at hwm
        rcases hwm with h1 | h2
        · exact (hdir_adj u (mate u) (Finset.mem_filter.mp h1).2).2.2.2 rfl
        · obtain ⟨q, _, hqeq⟩ := Finset.mem_image.mp h2
          exact hm_pad u hpu q hqeq.symm
      let B₅ : Finset α := N \ (B₁ ∪ B₂)
      have hun : B₁ ∪ B₂ ∪ ∅ ∪ ∅ ∪ B₅ = N := by
        simp only [B₅, Finset.union_empty]
        exact Finset.union_sdiff_of_subset (Finset.union_subset hB₁_sub hB₂_subN)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, _, _, hb5⟩ :=
        exists_fiveBlock_ranking h12 (Finset.disjoint_empty_right _)
          (Finset.disjoint_empty_right _)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
          (Finset.disjoint_empty_left _) hun
      have hNcard : N.card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := u)
      have hdeg_ge : k ≤ G.degree u := by
        rw [← hNcard]
        have hle := Finset.card_le_card (Finset.union_subset hB₁_sub hB₂_subN)
        rw [Finset.card_union_of_disjoint h12, Finset.card_singleton, hB₂_card] at hle
        omega
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G u w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G u w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G u w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G u w₂).mpr h2) heq
      · intro q hq; exact absurd hq (hpu q)
      · intro _
        refine ⟨?_, by omega, ?_⟩
        · have := hb1 (mate u) (Finset.mem_singleton_self _)
          simp only [B₁, Finset.card_singleton] at this; omega
        · intro w hadj hne hle
          have hwN : w ∈ N := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
          by_cases hwB₂ : w ∈ B₂
          · have hwm := hB₂_sub hwB₂
            rw [Finset.mem_union] at hwm
            rcases hwm with h1 | h2
            · left; exact (Finset.mem_filter.mp h1).2
            · right
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
              exact ⟨q, rfl, (Finset.mem_filter.mp hq).2⟩
          · exfalso
            have hwB₅ : w ∈ B₅ := by
              simp only [B₅, Finset.mem_sdiff, Finset.mem_union, B₁, Finset.mem_singleton]
              exact ⟨hwN, fun h ↦ h.elim hne hwB₂⟩
            have := hb5 w hwB₅
            simp only [B₁, Finset.card_singleton, hB₂_card, Finset.card_empty] at this
            omega
    · have hexq : ∃ q₀ : Fin 3, u = b q₀ := by
        by_contra hno; push_neg at hno; exact hpu hno
      obtain ⟨q₀, rfl⟩ := hexq
      let N := G.neighborFinset (b q₀)
      let B₁ : Finset α := {b (q₀ + 1)}
      let B₃ : Finset α := {b (q₀ + 2)}
      let B₅ : Finset α := Finset.univ.filter fun x ↦ don q₀ x = true
      have hB₁_sub : B₁ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj q₀)
      have hB₃_sub : B₃ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj2 q₀)
      have hB₅_sub : B₅ ⊆ N := by
        intro w hw
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (hdon_can q₀ w (Finset.mem_filter.mp hw).2).2
      have h13 : Disjoint B₁ B₃ := by
        rw [Finset.disjoint_singleton]
        exact fun h ↦ fin3_add1_ne_add2_ro q₀ (hb_inj h)
      have h15 : Disjoint B₁ B₅ := by
        rw [Finset.disjoint_left]; intro w h1 h5
        rw [Finset.mem_singleton.mp h1] at h5
        exact (hdon_can q₀ _ (Finset.mem_filter.mp h5).2).1 (q₀ + 1) rfl
      have h35 : Disjoint B₃ B₅ := by
        rw [Finset.disjoint_left]; intro w h3 h5
        rw [Finset.mem_singleton.mp h3] at h5
        exact (hdon_can q₀ _ (Finset.mem_filter.mp h5).2).1 (q₀ + 2) rfl
      let rem : Finset α := N \ (B₁ ∪ B₃ ∪ B₅)
      have hrem_card : 2 * k - 2 ≤ rem.card := by
        have hsub : B₁ ∪ B₃ ∪ B₅ ⊆ N := Finset.union_subset (Finset.union_subset hB₁_sub hB₃_sub) hB₅_sub
        have hsd : rem.card + (B₁ ∪ B₃ ∪ B₅).card = N.card := Finset.card_sdiff_add_card_eq_card hsub
        have hu : (B₁ ∪ B₃ ∪ B₅).card = 1 + 1 + B₅.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h15, h35⟩),
            Finset.card_union_of_disjoint h13, Finset.card_singleton, Finset.card_singleton]
        have hNcard : N.card = G.degree (b q₀) := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b q₀)
        have hcap := hdon_cap q₀
        have hdeg := hb_deg q₀
        change B₅.card ≤ G.degree (b q₀) - 2 * k at hcap
        omega
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ rem.card by omega)
      let B₄ : Finset α := rem \ B₂
      have hB₄_card : k - 1 ≤ B₄.card := by
        have hsd : B₄.card + B₂.card = rem.card := Finset.card_sdiff_add_card_eq_card hB₂_sub
        omega
      have hrem_disj : Disjoint (B₁ ∪ B₃ ∪ B₅) rem := Finset.disjoint_sdiff
      have h12 : Disjoint B₁ B₂ :=
        (hrem_disj.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)).mono_right hB₂_sub
      have h14 : Disjoint B₁ B₄ :=
        (hrem_disj.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)).mono_right Finset.sdiff_subset
      have h23 : Disjoint B₂ B₃ :=
        ((hrem_disj.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)).mono_right hB₂_sub).symm
      have h24 : Disjoint B₂ B₄ := Finset.disjoint_sdiff
      have h25 : Disjoint B₂ B₅ :=
        ((hrem_disj.mono_left Finset.subset_union_right).mono_right hB₂_sub).symm
      have h34 : Disjoint B₃ B₄ :=
        (hrem_disj.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)).mono_right Finset.sdiff_subset
      have h45 : Disjoint B₄ B₅ :=
        ((hrem_disj.mono_left Finset.subset_union_right).mono_right Finset.sdiff_subset).symm
      have hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ = N := by
        ext w
        simp only [Finset.mem_union, B₄, rem, Finset.mem_sdiff]
        constructor
        · rintro ((((h | h) | h) | h) | h)
          · exact hB₁_sub h
          · exact (Finset.mem_sdiff.mp (hB₂_sub h)).1
          · exact hB₃_sub h
          · exact h.1.1
          · exact hB₅_sub h
        · intro hw
          by_cases h1 : w ∈ B₁
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · by_cases h3 : w ∈ B₃
            · exact Or.inl (Or.inl (Or.inr h3))
            · by_cases h5 : w ∈ B₅
              · exact Or.inr h5
              · by_cases h2 : w ∈ B₂
                · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
                · exact Or.inl (Or.inr ⟨⟨hw, by simp [h1, h3, h5]⟩, h2⟩)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, hb3, _, hb5⟩ :=
        exists_fiveBlock_ranking h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hun
      have hNcard : N.card = G.degree (b q₀) := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b q₀)
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G _ w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G _ w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G _ w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G _ w₂).mpr h2) heq
      · intro q hq
        have hqq : q₀ = q := hb_inj hq
        subst hqq
        refine ⟨?_, ?_, ?_⟩
        · have := hb1 (b (q₀ + 1)) (Finset.mem_singleton_self _)
          simp only [B₁, Finset.card_singleton] at this; omega
        · have := hb3 (b (q₀ + 2)) (Finset.mem_singleton_self _)
          simp only [B₁, B₃, Finset.card_singleton, hB₂_card] at this; omega
        · intro x hx
          have := hb5 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          simp only [B₁, B₃, Finset.card_singleton, hB₂_card] at this
          omega
      · intro hp; exact absurd rfl (hp q₀)
  choose rank hrank using hrank_ex
  let prof : GraphProfile G :=
    { rank := rank
      rank_pos := fun u w hw ↦ ((hrank u).1 w hw).1
      rank_le := fun u w hw ↦ ((hrank u).1 w hw).2
      rank_self := fun u ↦ (hrank u).2.1 u (G.loopless u)
      rank_inj := fun u w₁ w₂ h1 h2 heq ↦ (hrank u).2.2.1 w₁ w₂ h1 h2 heq }
  intro hbound
  obtain ⟨μ, hμ⟩ := hbound prof
  refine not_isKStable_of_party_relaxed G prof.rank k b hb_inj isPad mate hb_adj ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ hμ
  · intro q
    have ⟨h1, h2, _⟩ := (hrank (b q)).2.2.2.1 q rfl
    show rank (b q) (b (q + 1)) + k ≤ rank (b q) (b (q + 2)); omega
  · intro q
    have ⟨_, h2, _⟩ := (hrank (b q)).2.2.2.1 q rfl
    have hself : rank (b q) (b q) = G.degree (b q) + 1 := (hrank (b q)).2.1 (b q) (G.loopless _)
    have hdeg := hb_deg q
    show rank (b q) (b (q + 2)) + k ≤ rank (b q) (b q); omega
  · intro q y _
    by_cases hp : isPad y
    · exact Or.inr hp
    · left; by_contra hno; push_neg at hno; exact hp hno
  · intro x q hp; exact hp q
  · intro x hp
    exact ⟨hm_pad x hp, hm_inv x hp, hm_adj x hp, ((hrank x).2.2.2.2 hp).1⟩
  · intro x hp
    have hself : rank x x = G.degree x + 1 := (hrank x).2.1 x (G.loopless x)
    have := ((hrank x).2.2.2.2 hp).2.1
    show k < rank x x; omega
  · intro x y hp hadj hne hrk
    rcases ((hrank x).2.2.2.2 hp).2.2 y hadj hne hrk with hdir | ⟨q, rfl, hdon⟩
    · left
      have hpy : isPad y := (hdir_adj x y hdir).2.1
      refine ⟨hpy, ?_⟩
      by_contra hle; push_neg at hle
      have hnex : x ≠ mate y := fun h ↦ (hdir_adj x y hdir).2.2.2 (by rw [h, hm_inv y hpy])
      rcases ((hrank y).2.2.2.2 hpy).2.2 x hadj.symm hnex hle with hdyx | ⟨q, hxq, _⟩
      · have := hdir_asym x y hdir; rw [hdyx] at this; exact Bool.noConfusion this
      · exact hp q hxq
    · right
      refine ⟨q, rfl, ?_⟩
      have ⟨_, h2, hdon_rk⟩ := (hrank (b q)).2.2.2.1 q rfl
      have hge := hdon_rk x hdon
      show rank (b q) (b (q + 2)) + k ≤ rank (b q) x; omega

/-- Threshold form of `not_graphBound_of_triangle_pad_matching_cut`. -/
theorem graphThreshold_ge_of_triangle_pad_matching_cut [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (b : Fin 3 → α) (hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)))
    (hb_deg : ∀ r : Fin 3, 2 * k ≤ G.degree (b r))
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hcut : ∀ S : Finset α, (∀ x ∈ S, ∀ r : Fin 3, x ≠ b r) →
      S.card * (k - 1) ≤
        touchEdges
          { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
            symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
              ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
            loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj } S +
        ∑ r : Fin 3, min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card) :
    k + 1 ≤ graphThreshold G := by
  have hnot := not_graphBound_of_triangle_pad_matching_cut hk b hb_adj hb_deg mate hm_pad hm_inv hm_adj hcut
  by_contra hlt; push_neg at hlt
  have hle : graphThreshold G ≤ k := by omega
  exact hnot ((graphThreshold_spec G).2.of_le hle)

end RelaxedObstruction

section TouchEdgesHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact double-counting of touching edges against degrees inside `S` and intra-`S` ordered edges:
`2 * touchEdges H S + |{(u, v) ∈ S × S : H.Adj u v}| = 2 * ∑ x ∈ S, H.degree x`. -/
private lemma two_mul_touchEdges_add_intra (H : SimpleGraph α) [DecidableRel H.Adj] (S : Finset α) :
    2 * touchEdges H S + ((S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2).card =
      2 * ∑ x ∈ S, H.degree x := by
  classical
  -- Partition `H.edgeFinset.filter (touches S)` into `E_in` (both endpoints in `S`) and `E_cross` (one in `S`, one outside).
  let E_touch := H.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e
  let E_in := H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S
  let E_cross := E_touch \ E_in
  have hEin_sub : E_in ⊆ E_touch := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, he.2 u (by simp), by simp⟩
  have htouch_split : E_in.card + E_cross.card = touchEdges H S := by
    change E_in.card + (E_touch \ E_in).card = E_touch.card
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hEin_sub
  -- `2 * E_in.card = ((S ×ˢ S).filter Adj).card`.
  have hEin_card : 2 * E_in.card = ((S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2).card := by
    let P_in := (S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2
    have hmap : ∀ e ∈ E_in, (P_in.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he.1
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (Prod.mk.inj h).1
        have huS : u ∈ S := he.2 u (by simp)
        have hvS : v ∈ S := he.2 v (by simp)
        have hset : (P_in.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, P_in, Finset.mem_product, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, h | h⟩; exact Or.inl h; exact Or.inr h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨huS, hvS⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hvS, huS⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair hne]
    have hcard := Finset.card_eq_sum_card_fiberwise (s := P_in) (t := E_in)
      (f := fun p ↦ s(p.1, p.2)) (by
        intro ⟨a, b⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hp.2, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hp.1.1; exact hp.1.2⟩)
    rw [hcard, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  -- `E_cross.card = ((S ×ˢ Sᶜ).filter Adj).card`.
  have hEcross_card : E_cross.card = ((S ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨⟨hp.2, a, hp.1.1, by simp⟩, fun h ↦ hp.1.2 (h.2 b (by simp))⟩
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1.1.1 h2.1.2
    · intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨⟨hadj, v, hvS, hve⟩, hnotin⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hnotboth : ¬ (a ∈ S ∧ b ∈ S) := fun ⟨ha, hb⟩ ↦
          hnotin ⟨hadj, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl; exact ha; exact hb⟩
        have hadj' : H.Adj a b := H.mem_edgeSet.mp hadj
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · have hb : b ∉ S := fun hb ↦ hnotboth ⟨hvS, hb⟩
          exact ⟨(v, b), by simp [hvS, hb, hadj'], rfl⟩
        · have ha : a ∉ S := fun ha ↦ hnotboth ⟨ha, hvS⟩
          exact ⟨(v, a), by simp [hvS, ha, hadj'.symm], Sym2.eq_swap⟩
  -- `∑ x ∈ S, H.degree x = ((S ×ˢ S).filter Adj).card + ((S ×ˢ Sᶜ).filter Adj).card`.
  have hdeg_sum : ∑ x ∈ S, H.degree x =
      ((S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2).card +
      ((S ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2).card := by
    have hall : ((S ×ˢ Finset.univ).filter fun p ↦ H.Adj p.1 p.2).card = ∑ x ∈ S, H.degree x := by
      have h1 : ((S ×ˢ Finset.univ).filter fun p ↦ H.Adj p.1 p.2) =
          S.biUnion fun x ↦ (H.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩; simp [SimpleGraph.mem_neighborFinset]
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
        obtain ⟨_, _, rfl, _⟩ := h1; obtain ⟨_, _, hx, _⟩ := h2; exact hne hx.symm
    rw [← hall, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, Finset.mem_compl]
      tauto
    · rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1 h2
      exact h2.1.2 h1.1.2
  omega

/-- Exact double-counting of touching edges against total degrees and complement-`S` ordered edges:
`2 * touchEdges H S + |{(u, v) ∈ Sᶜ × Sᶜ : H.Adj u v}| = ∑ v : α, H.degree v`. -/
private lemma two_mul_touchEdges_add_compl (H : SimpleGraph α) [DecidableRel H.Adj] (S : Finset α) :
    2 * touchEdges H S + ((Sᶜ ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2).card =
      ∑ v : α, H.degree v := by
  classical
  have htot : 2 * H.edgeFinset.card = ∑ v : α, H.degree v := by
    have hu := two_mul_touchEdges_add_intra H Finset.univ
    have ht : touchEdges H Finset.univ = H.edgeFinset.card := by
      unfold touchEdges
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _; induction e using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
    have ha : ((Finset.univ ×ˢ Finset.univ).filter fun p : α × α ↦ H.Adj p.1 p.2).card =
        ∑ v : α, H.degree v := by
      have h1 : ((Finset.univ ×ˢ Finset.univ).filter fun p : α × α ↦ H.Adj p.1 p.2) =
          Finset.univ.biUnion fun x ↦ (H.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩; simp [SimpleGraph.mem_neighborFinset]
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
        obtain ⟨_, _, rfl, _⟩ := h1; obtain ⟨_, _, hx, _⟩ := h2; exact hne hx.symm
    rw [ht, ha] at hu; omega
  let E_touch := H.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e
  let E_out := H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Sᶜ
  have hpart : E_touch.card + E_out.card = H.edgeFinset.card := by
    have hdisj : Disjoint E_touch E_out := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      obtain ⟨v, hvS, hve⟩ := h1.2
      exact (Finset.mem_compl.mp (h2.2 v hve)) hvS
    have hun : E_touch ∪ E_out = H.edgeFinset := by
      ext e; simp only [Finset.mem_union, E_touch, E_out, Finset.mem_filter, Finset.mem_compl]
      constructor
      · rintro (h | h); exact h.1; exact h.1
      · intro he; by_cases h : ∃ v ∈ S, v ∈ e
        · exact Or.inl ⟨he, h⟩
        · push_neg at h; exact Or.inr ⟨he, fun v hv hvS ↦ h v hvS hv⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hEout_card : 2 * E_out.card = ((Sᶜ ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2).card := by
    let P_out := (Sᶜ ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2
    have hmap : ∀ e ∈ E_out, (P_out.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he.1
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (Prod.mk.inj h).1
        have hu : u ∈ Sᶜ := he.2 u (by simp)
        have hv : v ∈ Sᶜ := he.2 v (by simp)
        have hset : (P_out.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, P_out, Finset.mem_product, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, h | h⟩; exact Or.inl h; exact Or.inr h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hu, hv⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hv, hu⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair hne]
    have hcard := Finset.card_eq_sum_card_fiberwise (s := P_out) (t := E_out)
      (f := fun p ↦ s(p.1, p.2)) (by
        intro ⟨a, b⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hp.2, fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hp.1.1; exact hp.1.2⟩)
    rw [hcard, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * E_touch.card + ((Sᶜ ×ˢ Sᶜ).filter fun p ↦ H.Adj p.1 p.2).card = ∑ v : α, H.degree v
  omega

omit [Fintype α] in
/-- Trivial upper bound on loopless ordered pairs inside any finset `A`: at most `|A| * (|A| - 1)`. -/
private lemma card_adj_pairs_le (H : SimpleGraph α) [DecidableRel H.Adj] (A : Finset α) :
    ((A ×ˢ A).filter fun p ↦ H.Adj p.1 p.2).card ≤ A.card * (A.card - 1) := by
  have hsub : ((A ×ˢ A).filter fun p ↦ H.Adj p.1 p.2) ⊆
      (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 := fun ⟨u, v⟩ hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, H.ne_of_adj hp.2⟩
  have hdiag : ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).card = A.card * (A.card - 1) := by
    have hsplit : ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card +
        ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).card = (A ×ˢ A).card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := A ×ˢ A) (p := fun p ↦ p.1 = p.2)
    have hdiag_eq : ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card = A.card := by
      have : ((A ×ˢ A).filter fun p ↦ p.1 = p.2) =
          A.image (fun x ↦ (x, x)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    rw [Finset.card_product] at hsplit
    have hmul : A.card * A.card = A.card + A.card * (A.card - 1) := by
      cases hc : A.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ, add_comm]
    omega
  exact (Finset.card_le_card hsub).trans hdiag.le


/-- **Unified dense odd-order degree-sum lower bound.**
If `G` has odd order `n`, `2 ≤ m`, `n + 5 ≤ 4 * m`, minimum degree `δ(G) ≥ 2m - 1`, and
total degree sum satisfying `2 * (n - 3) * (m - 2) + (n - 3) + 12 * (m - 1) ≤ (∑ v, G.degree v) + 6`,
then `m ≤ graphThreshold G`. Both Theorem 43a (odd order via handshaking parity) and
Theorem 43b (even order via deleting a minimum-degree vertex) reduce directly to this lemma. -/
private lemma graphThreshold_ge_of_odd_minDeg_sum
    {G : SimpleGraph α} [DecidableRel G.Adj] {m : ℕ}
    (hodd : ¬ 2 ∣ Fintype.card α)
    (hm : 2 ≤ m)
    (hn_hi : Fintype.card α + 5 ≤ 4 * m)
    (hmin : ∀ v, 2 * m - 1 ≤ G.degree v)
    (hsum : 2 * (Fintype.card α - 3) * (m - 2) + (Fintype.card α - 3) + 12 * (m - 1) ≤
      (∑ v : α, G.degree v) + 6) :
    m ≤ graphThreshold G := by
  classical
  have hne_α : Nonempty α := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : Fintype.card α = 0 := Fintype.card_eq_zero
    exact hodd ⟨0, by omega⟩
  obtain ⟨u₀⟩ := hne_α
  have hdeg_lt : ∀ v : α, G.degree v < Fintype.card α := fun v ↦ G.degree_lt_card_verts v
  have hn5 : 5 ≤ Fintype.card α := by
    have := hmin u₀; have := hdeg_lt u₀
    have hne4 : Fintype.card α ≠ 4 := fun h ↦ hodd ⟨2, by omega⟩
    omega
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
  have hb_inj : Function.Injective b := by
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h
    have h1 : u₀ ≠ v₀ := G.ne_of_adj huv
    have h2 : u₀ ≠ w₀ := G.ne_of_adj huw
    have h3 : v₀ ≠ w₀ := G.ne_of_adj hvw
    match r₁, r₂ with
    | 0, 0 => rfl
    | 0, 1 => exact absurd h h1
    | 0, 2 => exact absurd h h2
    | 1, 0 => exact absurd h h1.symm
    | 1, 1 => rfl
    | 1, 2 => exact absurd h h3
    | 2, 0 => exact absurd h h2.symm
    | 2, 1 => exact absurd h h3.symm
    | 2, 2 => rfl
  let B : Finset α := {u₀, v₀, w₀}
  have hB_mem : ∀ y, y ∈ B ↔ ∃ r : Fin 3, y = b r := by
    intro y; simp only [B, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨⟨r, hr⟩, rfl⟩
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
  have hB_card : B.card = 3 := by
    have h1 : u₀ ≠ v₀ := G.ne_of_adj huv
    have h2 : u₀ ≠ w₀ := G.ne_of_adj huw
    have h3 : v₀ ≠ w₀ := G.ne_of_adj hvw
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  let P : Finset α := Finset.univ.filter fun y ↦ ∀ r : Fin 3, y ≠ b r
  have hP_eq : P = Finset.univ \ B := by
    ext y; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hB_mem]
    push_neg; rfl
  have hP_card : P.card + 3 = Fintype.card α := by
    rw [hP_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB_card]; omega
  have hP_even : 2 ∣ P.card := by
    rcases Nat.even_or_odd (Fintype.card α) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact absurd ⟨t, by omega⟩ hodd
    · exact ⟨t - 1, by omega⟩
  have hP_deg : ∀ x ∈ P, (2 * m - 1) - 3 ≤ (P.filter (G.Adj x)).card := by
    intro x _
    have hsub : (G.neighborFinset x) \ B ⊆ P.filter (G.Adj x) := by
      intro y hy
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨by rw [hP_eq, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hy.2⟩, hy.1⟩
    have hcard_le := Finset.card_le_card hsub
    have hdiff := Finset.le_card_sdiff B (G.neighborFinset x)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hB_card] at hdiff
    have hx := hmin x
    omega
  obtain ⟨ν, hν_acc, hν_supp⟩ := exists_pm_of_minDeg_half (G := G) hP_even
    (fun u hu ↦ by have := hP_deg u hu; omega)
  let k : ℕ := m - 1
  have hk1 : 1 ≤ k := by omega
  have hge := graphThreshold_ge_of_triangle_pad_matching_cut (G := G) hk1 b hb_adj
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
    (by
      intro S hS_sub
      let H : SimpleGraph α :=
        { Adj := fun u v ↦ (∀ r, u ≠ b r) ∧ (∀ r, v ≠ b r) ∧ G.Adj u v ∧ v ≠ ν.val u
          symm := fun u v ⟨hu, hv, huv, hne⟩ ↦
            ⟨hv, hu, huv.symm, fun h ↦ hne (by rw [h, ν.2 v])⟩
          loopless := fun u ⟨_, _, huu, _⟩ ↦ G.loopless u huu }
      -- Compute `H.degree x` for `x ∈ P` and `x ∉ P`.
      have hH_deg_pad : ∀ x ∈ P, H.degree x + 1 + (Finset.univ.filter fun r : Fin 3 ↦ G.Adj (b r) x).card = G.degree x := by
        intro x hxP
        have hx : ∀ r, x ≠ b r := (Finset.mem_filter.mp hxP).2
        have hmx_ne : ν.val x ≠ x := (hν_supp x).mpr hxP
        have hmx_adj : G.Adj x (ν.val x) := (hν_acc x).resolve_left hmx_ne
        have hmxP : ν.val x ∈ P := by
          have hne' : ν.val (ν.val x) ≠ ν.val x := by rw [ν.2 x]; exact hmx_ne.symm
          exact (hν_supp (ν.val x)).mp hne'
        have hmx : ∀ r, ν.val x ≠ b r := (Finset.mem_filter.mp hmxP).2
        let N_H := H.neighborFinset x
        let N_B := (G.neighborFinset x) ∩ B
        have hpart : G.neighborFinset x = N_H ∪ ({ν.val x} ∪ N_B) := by
          ext y
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, N_H, N_B, H, hB_mem]
          constructor
          · intro hxy
            by_cases hyB : ∃ r : Fin 3, y = b r
            · exact Or.inr (Or.inr ⟨hxy, hyB⟩)
            · push_neg at hyB
              by_cases hmy : y = ν.val x
              · exact Or.inr (Or.inl hmy)
              · exact Or.inl ⟨hx, hyB, hxy, hmy⟩
          · rintro (⟨_, _, hxy, _⟩ | rfl | ⟨hxy, _⟩)
            · exact hxy
            · exact hmx_adj
            · exact hxy
        have hd1 : Disjoint N_H ({ν.val x} ∪ N_B) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [N_H, SimpleGraph.mem_neighborFinset, H, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_inter, N_B, hB_mem] at hy1 hy2
          rcases hy2 with rfl | ⟨_, r, rfl⟩
          · exact hy1.2.2.2 rfl
          · exact hy1.2.1 r rfl
        have hd2 : Disjoint ({ν.val x} : Finset α) N_B := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rw [Finset.mem_singleton] at hy1; subst hy1
          simp only [N_B, Finset.mem_inter, hB_mem] at hy2
          obtain ⟨_, r, hr⟩ := hy2; exact hmx r hr
        have hNB_card : N_B.card = (Finset.univ.filter fun r : Fin 3 ↦ G.Adj (b r) x).card := by
          symm
          refine Finset.card_bij (fun r _ ↦ b r) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [N_B, Finset.mem_inter, SimpleGraph.mem_neighborFinset, hB_mem]
            exact ⟨hr.symm, r, rfl⟩
          · intro r₁ _ r₂ _ heq; exact hb_inj heq
          · intro y hy
            simp only [N_B, Finset.mem_inter, SimpleGraph.mem_neighborFinset, hB_mem] at hy
            obtain ⟨hxy, r, rfl⟩ := hy
            exact ⟨r, by simp [hxy.symm], rfl⟩
        have hcard := congr_arg Finset.card hpart
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hd1,
          Finset.card_union_of_disjoint hd2, Finset.card_singleton,
          SimpleGraph.card_neighborFinset_eq_degree, hNB_card] at hcard
        omega
      have hH_deg_B : ∀ r : Fin 3, H.degree (b r) = 0 := by
        intro r
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact hy.1 r rfl
      have hH_deg_ge : ∀ x ∈ P, 2 * k - 3 ≤ H.degree x := by
        intro x hxP
        have h1 := hH_deg_pad x hxP
        have h2 : (Finset.univ.filter fun r : Fin 3 ↦ G.Adj (b r) x).card ≤ 3 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have h3 := hmin x
        omega
      -- Case split on `k = 1` vs `S.card ≤ 2 * k - 3` vs `2 * k - 2 ≤ S.card`.
      by_cases hk_eq1 : k = 1
      · simp [hk_eq1]
      have hk2 : 2 ≤ k := by omega
      have hS_sub_P : S ⊆ P := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_sub x hx⟩
      by_cases hS_small : S.card ≤ 2 * k - 3
      · -- Case 1: `S.card ≤ 2k - 3`: `H` alone suffices without any party donations!
        have htouch := two_mul_touchEdges_add_intra H S
        have hintra := card_adj_pairs_le H S
        have hsum_deg : S.card * (2 * k - 3) ≤ ∑ x ∈ S, H.degree x := by
          calc S.card * (2 * k - 3)
              = ∑ _x ∈ S, (2 * k - 3) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ x ∈ S, H.degree x := Finset.sum_le_sum fun x hx ↦ hH_deg_ge x (hS_sub_P hx)
        have hquad : 2 * (S.card * (k - 1)) + S.card * (S.card - 1) ≤ 2 * (S.card * (2 * k - 3)) := by
          have h1 : 2 * (k - 1) + (S.card - 1) ≤ 2 * (2 * k - 3) := by omega
          calc 2 * (S.card * (k - 1)) + S.card * (S.card - 1)
              = S.card * (2 * (k - 1) + (S.card - 1)) := by ring
            _ ≤ S.card * (2 * (2 * k - 3)) := Nat.mul_le_mul_left S.card h1
            _ = 2 * (S.card * (2 * k - 3)) := by ring
        have h2touch : 2 * (S.card * (k - 1)) ≤ 2 * touchEdges H S := by omega
        have htouch_ge : S.card * (k - 1) ≤ touchEdges H S := by omega
        exact htouch_ge.trans (Nat.le_add_right _ _)
      · -- Case 2: `S.card ≥ 2k - 2`, so `T = P \ S` has `T.card ≤ 2k - 2`.
        let T : Finset α := P \ S
        have hST_card : T.card + S.card = P.card := Finset.card_sdiff_add_card_eq_card hS_sub_P
        have hT_le : T.card ≤ 2 * k - 2 := by omega
        -- Every party vertex `b r` has at least `G.degree (b r) - 2k` neighbors in `S`.
        have hmin_eq : ∀ r : Fin 3,
            min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card =
              G.degree (b r) - 2 * k := by
          intro r
          apply Nat.min_eq_left
          have hdeg_br : G.degree (b r) = 2 + (P.filter fun x ↦ G.Adj (b r) x).card := by
            have hNB : ((G.neighborFinset (b r)) ∩ B).card = 2 := by
              have hset : (G.neighborFinset (b r)) ∩ B = B.erase (b r) := by
                ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase, hB_mem]
                constructor
                · rintro ⟨hry, r', rfl⟩; exact ⟨(G.ne_of_adj hry).symm, r', rfl⟩
                · rintro ⟨hne, r', rfl⟩
                  refine ⟨?_, r', rfl⟩
                  have hrr' : r ≠ r' := fun h ↦ hne (congr_arg b h.symm)
                  rcases r with ⟨r, hr⟩; rcases r' with ⟨r', hr'⟩
                  match r, r' with
                  | 0, 0 => exact absurd rfl hrr'
                  | 0, 1 => exact huv
                  | 0, 2 => exact huw
                  | 1, 0 => exact huv.symm
                  | 1, 1 => exact absurd rfl hrr'
                  | 1, 2 => exact hvw
                  | 2, 0 => exact huw.symm
                  | 2, 1 => exact hvw.symm
                  | 2, 2 => exact absurd rfl hrr'
              rw [hset, Finset.card_erase_of_mem ((hB_mem (b r)).mpr ⟨r, rfl⟩), hB_card]
            have hdisj : Disjoint ((G.neighborFinset (b r)) ∩ B) (P.filter fun x ↦ G.Adj (b r) x) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              rw [Finset.mem_inter] at hy1
              rw [Finset.mem_filter, hP_eq, Finset.mem_sdiff] at hy2
              exact hy2.1.2 hy1.2
            have hun : ((G.neighborFinset (b r)) ∩ B) ∪ (P.filter fun x ↦ G.Adj (b r) x) =
                G.neighborFinset (b r) := by
              ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
                SimpleGraph.mem_neighborFinset, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
              tauto
            have hc := congr_arg Finset.card hun
            rw [Finset.card_union_of_disjoint hdisj, hNB, SimpleGraph.card_neighborFinset_eq_degree] at hc
            omega
          have hP_split : (P.filter fun x ↦ G.Adj (b r) x).card =
              (S.filter fun x ↦ G.Adj (b r) x).card + (T.filter fun x ↦ G.Adj (b r) x).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext x
              simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff]
              constructor
              · intro ⟨hxP, hadj⟩
                by_cases hxS : x ∈ S
                · exact Or.inl ⟨hxS, hadj⟩
                · exact Or.inr ⟨⟨hxP, hxS⟩, hadj⟩
              · rintro (⟨hxS, hadj⟩ | ⟨⟨hxP, _⟩, hadj⟩)
                · exact ⟨hS_sub_P hxS, hadj⟩
                · exact ⟨hxP, hadj⟩
            · rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_filter, T, Finset.mem_sdiff] at h1 h2
              exact h2.1.2 h1.1
          have hT_filt : (T.filter fun x ↦ G.Adj (b r) x).card ≤ T.card := Finset.card_filter_le _ _
          omega
        -- Complement bound on `H`: `2 * touchEdges H S + T.card * (T.card - 1) ≥ ∑ v, H.degree v`.
        have hcompl := two_mul_touchEdges_add_compl H S
        have hSc_eq : ((Sᶜ ×ˢ Sᶜ).filter fun p : α × α ↦ H.Adj p.1 p.2) =
            ((T ×ˢ T).filter fun p : α × α ↦ H.Adj p.1 p.2) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, T, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hu, hv⟩, hadj⟩
            exact ⟨⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1⟩, hu⟩,
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩, hv⟩⟩, hadj⟩
          · rintro ⟨⟨⟨_, hu⟩, ⟨_, hv⟩⟩, hadj⟩
            exact ⟨⟨hu, hv⟩, hadj⟩
        have hT_pairs := card_adj_pairs_le H T
        rw [hSc_eq] at hcompl
        -- Relate `∑ v, H.degree v` and `∑ r, (G.degree (b r) - 2 * k)` to `∑ v, G.degree v`.
        have hsum_H_split : ∑ v : α, H.degree v = ∑ x ∈ P, H.degree x := by
          rw [← Finset.sum_subset (Finset.subset_univ P)]
          intro v _ hvP
          rw [hP_eq, Finset.mem_sdiff] at hvP
          have hvB : v ∈ B := by tauto
          obtain ⟨r, rfl⟩ := (hB_mem v).mp hvB
          exact hH_deg_B r
        have hsum_G_split : ∑ v : α, G.degree v = (∑ x ∈ P, G.degree x) + ∑ r : Fin 3, G.degree (b r) := by
          have hdisj : Disjoint P B := by
            rw [hP_eq]; exact disjoint_sdiff_self_left
          have hun : P ∪ B = Finset.univ := by
            rw [hP_eq, Finset.sdiff_union_of_subset (Finset.subset_univ B)]
          have h1 : ∑ v : α, G.degree v = (∑ x ∈ P, G.degree x) + ∑ v ∈ B, G.degree v := by
            rw [← Finset.sum_union hdisj, hun]
          have hB_img : B = Finset.univ.image b := by
            ext y; simp [hB_mem, eq_comm]
          rw [h1, hB_img, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hb_inj h)]
        have hcross : ∑ x ∈ P, (Finset.univ.filter fun r : Fin 3 ↦ G.Adj (b r) x).card =
            ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card := by
          have hL : ∑ x ∈ P, (Finset.univ.filter fun r : Fin 3 ↦ G.Adj (b r) x).card =
              ∑ x ∈ P, ∑ r : Fin 3, if G.Adj (b r) x then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_filter]
          have hR : ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card =
              ∑ r : Fin 3, ∑ x ∈ P, if G.Adj (b r) x then 1 else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.card_filter]
          rw [hL, hR, Finset.sum_comm]
        have hdeg_b_eq : ∀ r : Fin 3, G.degree (b r) = 2 + (P.filter fun x ↦ G.Adj (b r) x).card := by
          intro r
          have hNB : ((G.neighborFinset (b r)) ∩ B).card = 2 := by
            have hset : (G.neighborFinset (b r)) ∩ B = B.erase (b r) := by
              ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase, hB_mem]
              constructor
              · rintro ⟨hry, r', rfl⟩; exact ⟨(G.ne_of_adj hry).symm, r', rfl⟩
              · rintro ⟨hne, r', rfl⟩
                refine ⟨?_, r', rfl⟩
                have hrr' : r ≠ r' := fun h ↦ hne (congr_arg b h.symm)
                rcases r with ⟨r, hr⟩; rcases r' with ⟨r', hr'⟩
                match r, r' with
                | 0, 0 => exact absurd rfl hrr'
                | 0, 1 => exact huv
                | 0, 2 => exact huw
                | 1, 0 => exact huv.symm
                | 1, 1 => exact absurd rfl hrr'
                | 1, 2 => exact hvw
                | 2, 0 => exact huw.symm
                | 2, 1 => exact hvw.symm
                | 2, 2 => exact absurd rfl hrr'
            rw [hset, Finset.card_erase_of_mem ((hB_mem (b r)).mpr ⟨r, rfl⟩), hB_card]
          have hdisj : Disjoint ((G.neighborFinset (b r)) ∩ B) (P.filter fun x ↦ G.Adj (b r) x) := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            rw [Finset.mem_inter] at hy1
            rw [Finset.mem_filter, hP_eq, Finset.mem_sdiff] at hy2
            exact hy2.1.2 hy1.2
          have hun : ((G.neighborFinset (b r)) ∩ B) ∪ (P.filter fun x ↦ G.Adj (b r) x) =
              G.neighborFinset (b r) := by
            ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
              SimpleGraph.mem_neighborFinset, hP_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto
          have hc := congr_arg Finset.card hun
          rw [Finset.card_union_of_disjoint hdisj, hNB, SimpleGraph.card_neighborFinset_eq_degree] at hc
          omega
        have hsum_pad : (∑ x ∈ P, H.degree x) + P.card + ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card =
            ∑ x ∈ P, G.degree x := by
          have : (∑ x ∈ P, H.degree x) + P.card = ∑ x ∈ P, (H.degree x + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          rw [← hcross, this, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x hx ↦ hH_deg_pad x hx
        have hsum_b : ∑ r : Fin 3, G.degree (b r) = 6 + ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card := by
          calc ∑ r : Fin 3, G.degree (b r)
              = ∑ r : Fin 3, (2 + (P.filter fun x ↦ G.Adj (b r) x).card) :=
                  Finset.sum_congr rfl fun r _ ↦ hdeg_b_eq r
            _ = (∑ _r : Fin 3, 2) + ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card :=
                  Finset.sum_add_distrib
            _ = 6 + ∑ r : Fin 3, (P.filter fun x ↦ G.Adj (b r) x).card := by simp
        have hsum_cap : (∑ r : Fin 3, (G.degree (b r) - 2 * k)) + 6 * k = ∑ r : Fin 3, G.degree (b r) := by
          have : (∑ r : Fin 3, (G.degree (b r) - 2 * k)) + ∑ _r : Fin 3, (2 * k) =
              ∑ r : Fin 3, G.degree (b r) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have := hmin (b r); omega
          have h6 : ∑ _r : Fin 3, (2 * k) = 6 * k := by simp; ring
          omega
        have hsum_comb : (∑ v : α, H.degree v) + 2 * (∑ r : Fin 3, (G.degree (b r) - 2 * k)) + P.card + 12 * k =
            (∑ v : α, G.degree v) + 6 := by
          omega
        have hT_quad : T.card * (T.card - 1) ≤ 2 * T.card * (k - 1) := by
          calc T.card * (T.card - 1)
              ≤ T.card * (2 * (k - 1)) := Nat.mul_le_mul_left T.card (by omega)
            _ = 2 * T.card * (k - 1) := by ring
        have hP_mul : 2 * P.card * (k - 1) = 2 * (S.card * (k - 1)) + 2 * T.card * (k - 1) := by
          have : P.card = S.card + T.card := by omega
          rw [this]; ring
        have hsum_rw : 2 * P.card * (k - 1) + P.card + 12 * k ≤ (∑ v : α, G.degree v) + 6 := by
          have hP_eq_n : P.card = Fintype.card α - 3 := by omega
          have hk_eq : k - 1 = m - 2 := by omega
          have hm1 : k = m - 1 := rfl
          rw [hP_eq_n, hk_eq, hm1]; exact hsum
        have hdon_eq : ∑ r : Fin 3, min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card =
            ∑ r : Fin 3, (G.degree (b r) - 2 * k) :=
          Finset.sum_congr rfl fun r _ ↦ hmin_eq r
        change S.card * (k - 1) ≤ touchEdges H S + _
        rw [hdon_eq]
        omega)
  have harith : k + 1 = m := by omega
  rwa [harith] at hge

end TouchEdgesHelpers

/-! ### Part 3: Universal dense lower bounds & even multipartite exact thresholds (Theorems 43a–43e) -/

section DenseRelaxedBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Theorem 43a (relaxed odd-order odd-minimum-degree lower bound).**
For every finite simple graph `G` on odd order `n = |V|` with `2 ≤ m`, `3 * m - 5 ≤ n`,
`n + 5 ≤ 4 * m`, and `δ(G) ≥ 2 * m - 1`, we have `m ≤ graphThreshold G`.
This improves Theorem 42a's `d / 2 = m - 1` bound by `+1` to `m` throughout the regime
`3 * m - 5 ≤ n ≤ 4 * m - 5` (using handshaking parity on the degree sum together with
Relaxed Lemma O and Generalized Hakimi). -/
theorem graphThreshold_ge_of_odd_minDeg_relaxed
    {G : SimpleGraph α} [DecidableRel G.Adj] {m : ℕ}
    (hodd : ¬ 2 ∣ Fintype.card α)
    (hm : 2 ≤ m)
    (hn_lo : 3 * m - 5 ≤ Fintype.card α)
    (hn_hi : Fintype.card α + 5 ≤ 4 * m)
    (hmin : ∀ v, 2 * m - 1 ≤ G.degree v) :
    m ≤ graphThreshold G := by
  classical
  -- Handshaking parity: `∑ v, G.degree v` is even while `n * (2m - 1)` is odd.
  have hsum_even : 2 ∣ ∑ v : α, G.degree v := by
    have h1 := two_mul_touchEdges_add_compl G ∅
    have h2 : touchEdges G ∅ = 0 := by
      unfold touchEdges; simp
    have h3 : (((∅ : Finset α)ᶜ ×ˢ (∅ : Finset α)ᶜ).filter fun p : α × α ↦ G.Adj p.1 p.2).card =
        2 * G.edgeFinset.card := by
      have hu := two_mul_touchEdges_add_intra G Finset.univ
      have ht : touchEdges G Finset.univ = G.edgeFinset.card := by
        unfold touchEdges
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro _; induction e using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
      have ha : ((Finset.univ ×ˢ Finset.univ).filter fun p : α × α ↦ G.Adj p.1 p.2).card =
          ∑ v : α, G.degree v := by
        have hbi : ((Finset.univ ×ˢ Finset.univ).filter fun p : α × α ↦ G.Adj p.1 p.2) =
            Finset.univ.biUnion fun x ↦ (G.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          ext ⟨x, y⟩; simp [SimpleGraph.mem_neighborFinset]
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
        · intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
          obtain ⟨_, _, rfl, _⟩ := h1; obtain ⟨_, _, hx, _⟩ := h2; exact hne hx.symm
      rw [ht, ha] at hu
      simp only [Finset.compl_empty]
      omega
    exact ⟨G.edgeFinset.card, by omega⟩
  have hsum_ge_base : Fintype.card α * (2 * m - 1) ≤ ∑ v : α, G.degree v := by
    calc Fintype.card α * (2 * m - 1)
        = ∑ _v : α, (2 * m - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ v : α, G.degree v := Finset.sum_le_sum fun v _ ↦ hmin v
  have hprod_odd : ¬ 2 ∣ Fintype.card α * (2 * m - 1) := by
    rcases Nat.even_or_odd (Fintype.card α) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact absurd ⟨q, by omega⟩ hodd
    · rintro ⟨t, ht⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have hcalc : (2 * q + 1) * (2 * (m' + 2) - 1) = 2 * (q * (2 * m' + 3) + m' + 1) + 1 := by
        show (2 * q + 1) * (2 * m' + 3) = _
        ring
      rw [hq] at ht
      omega
  have hsum_strict : Fintype.card α * (2 * m - 1) + 1 ≤ ∑ v : α, G.degree v := by
    by_contra hlt
    have heq : ∑ v : α, G.degree v = Fintype.card α * (2 * m - 1) := by omega
    rw [heq] at hsum_even
    exact hprod_odd hsum_even
  have hn5 : 5 ≤ Fintype.card α := by
    have hne : Nonempty α := by
      by_contra h; rw [not_nonempty_iff] at h
      exact hodd ⟨0, by rw [Fintype.card_eq_zero]⟩
    obtain ⟨u₀⟩ := hne
    have h1 := hmin u₀; have h2 := G.degree_lt_card_verts u₀
    have hne4 : Fintype.card α ≠ 4 := fun h ↦ hodd ⟨2, by omega⟩
    omega
  refine graphThreshold_ge_of_odd_minDeg_sum hodd hm hn_hi hmin ?_
  have hnl : 2 * (Fintype.card α - 3) * (m - 2) + (Fintype.card α - 3) + 12 * (m - 1) ≤
      Fintype.card α * (2 * m - 1) + 1 + 6 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', Fintype.card α = n' + 5 := ⟨Fintype.card α - 5, by omega⟩
    rw [hn'] at hn_lo ⊢
    have hlo' : 3 * m' + 1 ≤ n' + 5 := by omega
    have hsub1 : n' + 5 - 3 = n' + 2 := by omega
    have hsub2 : m' + 2 - 2 = m' := by omega
    have hsub3 : m' + 2 - 1 = m' + 1 := by omega
    have hsub4 : 2 * (m' + 2) - 1 = 2 * m' + 3 := by omega
    rw [hsub1, hsub2, hsub3, hsub4]
    nlinarith
  omega

/-- **Theorem 43b (relaxed even-order even-minimum-degree lower bound).**
For every nonempty finite simple graph `G` on even order `n = |V|` with `2 ≤ m`,
`8 * m - 6 ≤ 3 * n`, `n + 4 ≤ 4 * m`, and `δ(G) ≥ 2 * m`, we have `m ≤ graphThreshold G`.
This improves Theorem 42b's `(d - 1) / 2` bound to `d / 2` throughout the regime
`n + 4 ≤ 2 * d` and `4 * d - 6 ≤ 3 * n` (with `d = 2 * m ≥ 4`). -/
theorem graphThreshold_ge_of_even_minDeg_relaxed [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {m : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hm : 2 ≤ m)
    (hn_lo : 8 * m - 6 ≤ 3 * Fintype.card α)
    (hn_hi : Fintype.card α + 4 ≤ 4 * m)
    (hmin : ∀ v, 2 * m ≤ G.degree v) :
    m ≤ graphThreshold G := by
  classical
  -- Delete a vertex `v₀` of minimum degree in `G`.
  obtain ⟨v₀, _, hv₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset α) (fun v ↦ G.degree v) Finset.univ_nonempty
  let β := {v : α // v ≠ v₀}
  let H : SimpleGraph β := G.induce {v : α | v ≠ v₀}
  have hcardβ : Fintype.card β + 1 = Fintype.card α := by
    have h1 : Fintype.card β = (Finset.univ.erase v₀).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    omega
  have hoddβ : ¬ 2 ∣ Fintype.card β := by
    rcases heven with ⟨q, hq⟩; rintro ⟨t, ht⟩; omega
  have hdeg_eq : ∀ u : β, H.degree u + (if G.Adj u.1 v₀ then 1 else 0) = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := u),
      ← SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := u.1)]
    have hcard_er : (H.neighborFinset u).card = ((G.neighborFinset u.1).erase v₀).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset G u.1 w.1).mpr hw⟩
      · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
        exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H u _).mpr hy.2, rfl⟩
    rw [hcard_er]
    split_ifs with hadj
    · exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G u.1 v₀).mpr hadj)
    · rw [Finset.erase_eq_of_notMem (by rwa [SimpleGraph.mem_neighborFinset]), add_zero]
  have hdegβ : ∀ u : β, 2 * m - 1 ≤ H.degree u := by
    intro u
    have h1 := hdeg_eq u
    have h2 := hmin u.1
    split_ifs at h1 <;> omega
  have hsum_adj : (∑ u : β, if G.Adj u.1 v₀ then (1 : ℕ) else 0) = G.degree v₀ := by
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v₀)]
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact (SimpleGraph.mem_neighborFinset G v₀ u.1).mpr hu.2.symm
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨⟨y, (G.ne_of_adj hy).symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.symm⟩, rfl⟩
  have hsum_deg_β : (∑ u : β, H.degree u) + G.degree v₀ = ∑ u : β, G.degree u.1 := by
    rw [← hsum_adj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ hdeg_eq u
  have hsum_ge_v₀ : Fintype.card β * G.degree v₀ ≤ ∑ u : β, G.degree u.1 := by
    calc Fintype.card β * G.degree v₀
        = ∑ _u : β, G.degree v₀ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ u : β, G.degree u.1 := Finset.sum_le_sum fun u _ ↦ hv₀_min u.1 (Finset.mem_univ _)
  have hn6 : 6 ≤ Fintype.card α := by
    have h1 := hmin v₀; have h2 := G.degree_lt_card_verts v₀
    rcases heven with ⟨q, hq⟩; omega
  have hsum_H : (Fintype.card α - 2) * (2 * m) ≤ ∑ u : β, H.degree u := by
    have hv₀_ge : 2 * m ≤ G.degree v₀ := hmin v₀
    have h1 : (Fintype.card β - 1) * G.degree v₀ + G.degree v₀ = Fintype.card β * G.degree v₀ := by
      cases hc : Fintype.card β with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    have h2 : (Fintype.card β - 1) * (2 * m) ≤ (Fintype.card β - 1) * G.degree v₀ :=
      Nat.mul_le_mul_left _ hv₀_ge
    have hcard_eq : Fintype.card β - 1 = Fintype.card α - 2 := by omega
    rw [hcard_eq] at h1 h2
    omega
  have hlow : m ≤ graphThreshold H := by
    refine graphThreshold_ge_of_odd_minDeg_sum (G := H) hoddβ hm (by omega) hdegβ ?_
    have hnl : 2 * (Fintype.card β - 3) * (m - 2) + (Fintype.card β - 3) + 12 * (m - 1) ≤
        (Fintype.card α - 2) * (2 * m) + 6 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      obtain ⟨n', hn'⟩ : ∃ n', Fintype.card α = n' + 6 := ⟨Fintype.card α - 6, by omega⟩
      have hcard_eq : Fintype.card β - 3 = n' + 2 := by omega
      have hsub1 : Fintype.card α - 2 = n' + 4 := by omega
      have hsub2 : m' + 2 - 2 = m' := by omega
      have hsub3 : m' + 2 - 1 = m' + 1 := by omega
      have hlo' : 8 * m' + 10 ≤ 3 * (n' + 6) := by omega
      rw [hcard_eq, hsub1, hsub2, hsub3]
      nlinarith
    omega
  have hmono : graphThreshold H ≤ graphThreshold G :=
    graphThreshold_le (graphThreshold_spec G).1
      ((graphThreshold_spec G).2.of_injective Subtype.val Subtype.val_injective fun _ _ h ↦ h)
  exact hlow.trans hmono

/-- **Theorem 43c (width-1 threshold sandwich for dense even-order even-regular graphs).**
For every nonempty `d`-regular graph `G` on even order `n = |V|` with even `d ≥ 4`,
`n + 4 ≤ 2 * d`, and `4 * d - 6 ≤ 3 * n`, we have `d / 2 ≤ K(G) ≤ d / 2 + 1`.
This closes the width-2 gap of Theorem 42c (`d / 2 - 1 ≤ K(G) ≤ d / 2 + 1`) down to width 1
in the regime `n + 4 ≤ 2 * d` and `4 * d - 6 ≤ 3 * n`. -/
theorem graphThreshold_regular_even_width_one [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {d : ℕ}
    (heven_n : 2 ∣ Fintype.card α)
    (heven_d : 2 ∣ d) (hd4 : 4 ≤ d)
    (hn_hi : Fintype.card α + 4 ≤ 2 * d)
    (hn_lo : 4 * d - 6 ≤ 3 * Fintype.card α)
    (hreg : ∀ v, G.degree v = d) :
    d / 2 ≤ graphThreshold G ∧ graphThreshold G ≤ d / 2 + 1 := by
  refine ⟨?_, ?_⟩
  · rcases heven_d with ⟨m, rfl⟩
    have hm : 2 ≤ m := by omega
    have hlow := graphThreshold_ge_of_even_minDeg_relaxed (G := G) (m := m) heven_n hm
      (by omega) (by omega) (fun v ↦ (hreg v).ge)
    have hdiv : 2 * m / 2 = m := by omega
    rwa [hdiv]
  · exact graphThreshold_le (by omega) fun p ↦
      exists_isKStable_of_rank_self_le G p.rank _ p.rank_pos fun i ↦ by
        have h1 := p.rank_self i; have h2 := hreg i; omega

end DenseRelaxedBounds

section BalancedEvenMultipartite

/-- **Theorem 43d (exact threshold of dense balanced even `r`-partite graphs `K_{(2m)^r}`).**
For every `3 ≤ r`, `1 ≤ m` with `(r - 4) * m ≤ 3`,
`graphThreshold (K_{(2m)^r}) = (r - 1) * m`.
This includes all `K_{(2m)^3}` (`r = 3`), all `K_{(2m)^4}` (`r = 4`, for ALL `m ≥ 1`!),
`K_{2^5}, K_{4^5}, K_{6^5}`, `K_{2^6}`, and `K_{2^7}`. -/
theorem graphThreshold_completeMultipartite_even_eq {r m : ℕ}
    (hr : 3 ≤ r) (hm : 1 ≤ m) (hrm : (r - 4) * m ≤ 3) :
    graphThreshold (completeMultipartite (fun _ : Fin r ↦ 2 * m)) = (r - 1) * m := by
  classical
  let a : Fin r → ℕ := fun _ ↦ 2 * m
  let G := completeMultipartite a
  have hcard : Fintype.card ((i : Fin r) × Fin (a i)) = 2 * r * m := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, a, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hdeg : ∀ v : (i : Fin r) × Fin (a i), G.degree v = 2 * (r - 1) * m := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = Finset.univ.filter fun u : (i : Fin r) × Fin (a i) ↦ u.1 ≠ v.1 := by
      ext u; simp [SimpleGraph.mem_neighborFinset, G, completeMultipartite, ne_comm]
    rw [hfilt]
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset ((i : Fin r) × Fin (a i)))) (p := fun u ↦ u.1 = v.1)
    have hpart : (Finset.univ.filter fun u : (i : Fin r) × Fin (a i) ↦ u.1 = v.1).card = 2 * m := by
      have hbij : (Finset.univ.filter fun u : (i : Fin r) × Fin (a i) ↦ u.1 = v.1).card =
          (Finset.univ : Finset (Fin (2 * m))).card := by
        refine Finset.card_bij (fun u hu ↦ ?_) ?_ ?_ ?_
        · have heq : u.1 = v.1 := (Finset.mem_filter.mp hu).2
          exact u.2
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ h1 u₂ h2 heq
          have e1 : u₁.1 = v.1 := (Finset.mem_filter.mp h1).2
          have e2 : u₂.1 = v.1 := (Finset.mem_filter.mp h2).2
          exact Sigma.ext (e1.trans e2.symm) (heq_of_eq heq)
        · intro x _
          exact ⟨⟨v.1, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have huniv : (Finset.univ : Finset ((i : Fin r) × Fin (a i))).card = 2 * r * m := by
      rw [Finset.card_univ]; exact hcard
    have hr1 : 2 * r * m = 2 * (r - 1) * m + 2 * m := by
      cases hr_eq : r with
      | zero => omega
      | succ r' => simp only [Nat.add_sub_cancel]; ring
    rw [hpart, huniv] at hsplit
    change 2 * m + (Finset.univ.filter fun u : (i : Fin r) × Fin (a i) ↦ u.1 ≠ v.1).card = 2 * r * m at hsplit
    omega
  have hup : graphThreshold G ≤ (r - 1) * m := by
    have hpos : 1 ≤ (r - 1) * m := by
      have hr1 : 1 ≤ r - 1 := by omega
      exact Nat.mul_pos hr1 hm
    refine graphThreshold_completeMultipartite_le_even a ?_ hpos ?_
    · rw [hcard]; exact ⟨r * m, by ring⟩
    · intro v; rw [hdeg v]; exact le_of_eq (by ring)
  apply le_antisymm hup
  by_cases hr3 : r = 3
  · subst hr3
    let f : Fin 3 × Fin (2 * m) → ((i : Fin 3) × Fin (a i)) := fun p ↦ ⟨p.1, p.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
      have hi : i₁ = i₂ := (Sigma.mk.inj h).1
      subst hi
      have hx : x₁ = x₂ := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext rfl hx
    have hge : graphThreshold (completeTripartite (2 * m)) ≤ graphThreshold G :=
      graphThreshold_le (graphThreshold_spec G).1
        ((graphThreshold_spec G).2.of_injective f hf_inj fun _ _ h ↦ h)
    rw [graphThreshold_completeTripartite_eq_even (t := 2 * m) (by omega) ⟨m, rfl⟩] at hge
    have harith : (3 - 1) * m = 2 * m := by omega
    rwa [harith]
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
    haveI : Nonempty ((i : Fin (r' + 4)) × Fin (a i)) :=
      ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, by change 0 < 2 * m; omega⟩⟩⟩
    have hrm' : r' * m ≤ 3 := by simpa using hrm
    have hsub : r' + 4 - 1 = r' + 3 := by omega
    have hlow := graphThreshold_ge_of_even_minDeg_relaxed (G := G) (m := (r' + 3) * m)
      (by rw [hcard]; exact ⟨(r' + 4) * m, by ring⟩)
      (by nlinarith)
      (by rw [hcard]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith))
      (by rw [hcard]; nlinarith)
      (fun v ↦ by rw [hdeg v, hsub]; exact le_of_eq (by ring))
    rwa [hsub]

/-- **Theorem 43e (exact stability threshold of cocktail party graphs `K_{2^r}` for `3 ≤ r ≤ 7`).**
For every `3 ≤ r ≤ 7`, the cocktail party graph `K_{2, 2, ..., 2}` (`r` parts of size 2) has
exact stability threshold `graphThreshold (K_{2^r}) = r - 1`. -/
theorem graphThreshold_cocktailParty_eq {r : ℕ} (hr3 : 3 ≤ r) (hr7 : r ≤ 7) :
    graphThreshold (completeMultipartite (fun _ : Fin r ↦ 2)) = r - 1 := by
  have h := graphThreshold_completeMultipartite_even_eq (r := r) (m := 1) hr3 le_rfl (by omega)
  simpa using h

end BalancedEvenMultipartite

section CompleteTripartiteSurplus

private lemma card_distinct_part_pairs_three {a b c : ℕ}
    (S : Finset ((i : Fin 3) × Fin (match i.val with | 0 => a | 1 => b | _ => c))) :
    ((S ×ˢ S).filter fun q ↦ q.1.1 ≠ q.2.1).card =
      2 * ((S.filter fun x ↦ x.1 = 0).card * (S.filter fun x ↦ x.1 = 1).card +
           (S.filter fun x ↦ x.1 = 0).card * (S.filter fun x ↦ x.1 = 2).card +
           (S.filter fun x ↦ x.1 = 1).card * (S.filter fun x ↦ x.1 = 2).card) := by
  let S0 := S.filter fun x ↦ x.1 = 0
  let S1 := S.filter fun x ↦ x.1 = 1
  let S2 := S.filter fun x ↦ x.1 = 2
  have hpart : (S ×ˢ S).filter (fun q ↦ q.1.1 ≠ q.2.1) =
      (((S0 ×ˢ S1) ∪ (S1 ×ˢ S0)) ∪ ((S0 ×ˢ S2) ∪ (S2 ×ˢ S0))) ∪ ((S1 ×ˢ S2) ∪ (S2 ×ˢ S1)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, S0, S1, S2]
    rcases u with ⟨⟨ui, hui⟩, ux⟩; rcases v with ⟨⟨vi, hvi⟩, vx⟩
    match ui, vi with
    | 0, 0 | 1, 1 | 2, 2 => simp
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => simp [Fin.ext_iff]
  have hd_pair : ∀ (i j k l : Fin 3), (i ≠ k ∨ j ≠ l) →
      Disjoint ((S.filter fun x ↦ x.1 = i) ×ˢ (S.filter fun x ↦ x.1 = j))
               ((S.filter fun x ↦ x.1 = k) ×ˢ (S.filter fun x ↦ x.1 = l)) := by
    intro i j k l hne
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    rcases hne with h | h
    · exact h (h1.1.2.symm.trans h2.1.2)
    · exact h (h1.2.2.symm.trans h2.2.2)
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product]; ring
  · exact hd_pair 1 2 2 1 (by decide)
  · exact hd_pair 0 2 2 0 (by decide)
  · exact hd_pair 0 1 1 0 (by decide)
  · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hd_pair 0 1 0 2 (by decide), hd_pair 1 0 0 2 (by decide)⟩,
           ⟨hd_pair 0 1 2 0 (by decide), hd_pair 1 0 2 0 (by decide)⟩⟩
  · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨⟨hd_pair 0 1 1 2 (by decide), hd_pair 1 0 1 2 (by decide)⟩,
            ⟨hd_pair 0 2 1 2 (by decide), hd_pair 2 0 1 2 (by decide)⟩⟩,
           ⟨⟨hd_pair 0 1 2 1 (by decide), hd_pair 1 0 2 1 (by decide)⟩,
            ⟨hd_pair 0 2 2 1 (by decide), hd_pair 2 0 2 1 (by decide)⟩⟩⟩

private lemma card_eq_sum_parts_three {a b c : ℕ}
    (S : Finset ((i : Fin 3) × Fin (match i.val with | 0 => a | 1 => b | _ => c))) :
    S.card = (S.filter fun x ↦ x.1 = 0).card +
             (S.filter fun x ↦ x.1 = 1).card +
             (S.filter fun x ↦ x.1 = 2).card := by
  have h1 : S = ((S.filter fun x ↦ x.1 = 0) ∪ (S.filter fun x ↦ x.1 = 1)) ∪
      (S.filter fun x ↦ x.1 = 2) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases x with ⟨⟨i, hi⟩, vx⟩
    match i with | 0 | 1 | 2 => simp [Fin.ext_iff]
  have hd01 : Disjoint (S.filter fun x ↦ x.1 = 0) (S.filter fun x ↦ x.1 = 1) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hd02 : Disjoint (S.filter fun x ↦ x.1 = 0) (S.filter fun x ↦ x.1 = 2) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hd12 : Disjoint (S.filter fun x ↦ x.1 = 1) (S.filter fun x ↦ x.1 = 2) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
  conv_lhs => rw [h1]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]

private def triPadMate {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hodd : ¬ 2 ∣ (a + b + c))
    (hbal0 : 2 * (a - 1) ≤ a + b + c - 3)
    (hbal1 : 2 * (b - 1) ≤ a + b + c - 3)
    (hbal2 : 2 * (c - 1) ≤ a + b + c - 3) :
    ((i : Fin 3) × Fin (match i.val with | 0 => a | 1 => b | _ => c)) →
    ((i : Fin 3) × Fin (match i.val with | 0 => a | 1 => b | _ => c))
  | ⟨⟨0, _⟩, ⟨0, hv⟩⟩ => ⟨0, ⟨0, hv⟩⟩
  | ⟨⟨1, _⟩, ⟨0, hv⟩⟩ => ⟨1, ⟨0, hv⟩⟩
  | ⟨⟨2, _⟩, ⟨0, hv⟩⟩ => ⟨2, ⟨0, hv⟩⟩
  | ⟨⟨0, _⟩, ⟨j + 1, hv⟩⟩ =>
      let x01 := ((a - 1) + (b - 1) - (c - 1)) / 2
      if hj : j < x01 then ⟨1, ⟨j + 1, by dsimp; omega⟩⟩
      else ⟨2, ⟨j - x01 + 1, by dsimp at hv ⊢; omega⟩⟩
  | ⟨⟨1, _⟩, ⟨j + 1, hv⟩⟩ =>
      let x01 := ((a - 1) + (b - 1) - (c - 1)) / 2
      let x02 := ((a - 1) + (c - 1) - (b - 1)) / 2
      if hj : j < x01 then ⟨0, ⟨j + 1, by dsimp; omega⟩⟩
      else ⟨2, ⟨x02 + (j - x01) + 1, by dsimp at hv ⊢; omega⟩⟩
  | ⟨⟨2, _⟩, ⟨j + 1, hv⟩⟩ =>
      let x01 := ((a - 1) + (b - 1) - (c - 1)) / 2
      let x02 := ((a - 1) + (c - 1) - (b - 1)) / 2
      if hj : j < x02 then ⟨0, ⟨x01 + j + 1, by dsimp; omega⟩⟩
      else ⟨1, ⟨x01 + (j - x02) + 1, by dsimp at hv ⊢; omega⟩⟩

private lemma triPadMate_props {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hodd : ¬ 2 ∣ (a + b + c))
    (hbal0 : 2 * (a - 1) ≤ a + b + c - 3)
    (hbal1 : 2 * (b - 1) ≤ a + b + c - 3)
    (hbal2 : 2 * (c - 1) ≤ a + b + c - 3)
    (x : (i : Fin 3) × Fin (match i.val with | 0 => a | 1 => b | _ => c))
    (hx : 1 ≤ x.2.val) :
    1 ≤ (triPadMate ha hb hc hodd hbal0 hbal1 hbal2 x).2.val ∧
    triPadMate ha hb hc hodd hbal0 hbal1 hbal2
      (triPadMate ha hb hc hodd hbal0 hbal1 hbal2 x) = x ∧
    (triPadMate ha hb hc hodd hbal0 hbal1 hbal2 x).1 ≠ x.1 := by
  have heven : 2 ∣ ((a - 1) + (b - 1) + (c - 1)) := by
    rcases Nat.even_or_odd (a + b + c) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd ⟨m, by omega⟩ hodd
    · exact ⟨m - 1, by omega⟩
  rcases heven with ⟨q, hq⟩
  rcases x with ⟨⟨i, hi⟩, ⟨v, hv⟩⟩
  cases v with
  | zero => simp at hx
  | succ j =>
    match i with
    | 0 =>
      dsimp only [triPadMate]
      by_cases h1 : j < ((a - 1) + (b - 1) - (c - 1)) / 2
      · rw [dif_pos h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        rw [dif_pos h1]
        rfl
      · rw [dif_neg h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        have hlt : j - ((a - 1) + (b - 1) - (c - 1)) / 2 < ((a - 1) + (c - 1) - (b - 1)) / 2 := by
          dsimp at hv; omega
        rw [dif_pos hlt]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    | 1 =>
      dsimp only [triPadMate]
      by_cases h1 : j < ((a - 1) + (b - 1) - (c - 1)) / 2
      · rw [dif_pos h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        rw [dif_pos h1]
        rfl
      · rw [dif_neg h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        have hnot : ¬ (((a - 1) + (c - 1) - (b - 1)) / 2 +
            (j - ((a - 1) + (b - 1) - (c - 1)) / 2) < ((a - 1) + (c - 1) - (b - 1)) / 2) := by omega
        rw [dif_neg hnot]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    | 2 =>
      dsimp only [triPadMate]
      by_cases h1 : j < ((a - 1) + (c - 1) - (b - 1)) / 2
      · rw [dif_pos h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        have hnot : ¬ (((a - 1) + (b - 1) - (c - 1)) / 2 + j <
            ((a - 1) + (b - 1) - (c - 1)) / 2) := by omega
        rw [dif_neg hnot]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      · rw [dif_neg h1]
        refine ⟨Nat.succ_pos _, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        dsimp only [triPadMate]
        have hnot : ¬ (((a - 1) + (b - 1) - (c - 1)) / 2 +
            (j - ((a - 1) + (c - 1) - (b - 1)) / 2) <
            ((a - 1) + (b - 1) - (c - 1)) / 2) := by omega
        rw [dif_neg hnot]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

private lemma three_mul_sym2_le_sq {x y z s : ℕ} (hs : s = x + y + z) :
    3 * (x * y + x * z + y * z) ≤ s * s := by
  have hsq : ((x : ℤ) - y) ^ 2 + ((x : ℤ) - z) ^ 2 + ((y : ℤ) - z) ^ 2 ≥ 0 := by positivity
  zify [hs]; linarith

private lemma triPad_case1_arith {p0 p1 p2 s0 s1 s2 s P k t : ℕ}
    (hk2 : 2 ≤ k) (hS2 : 2 ≤ s) (hP_eq : P = p0 + p1 + p2) (hS_sum : s = s0 + s1 + s2)
    (hP_ge : 2 * s + 2 ≤ P)
    (hp0 : 2 * k - 2 ≤ p1 + p2) (hp1 : 2 * k - 2 ≤ p0 + p2) (hp2 : 2 * k - 2 ≤ p0 + p1)
    (hb0 : 2 * p0 ≤ P) (hb1 : 2 * p1 ≤ P) (hb2 : 2 * p2 ≤ P)
    (htouch : t + (s0 * s1 + s0 * s2 + s1 * s2) + s ≥
      s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1)) :
    s * (k - 1) ≤ t := by
  have hcs_S : 3 * (s0 * s1 + s0 * s2 + s1 * s2) ≤ s * s := by
    have hsq : ((s0 : ℤ) - s1) ^ 2 + ((s0 : ℤ) - s2) ^ 2 + ((s1 : ℤ) - s2) ^ 2 ≥ 0 := by positivity
    zify [hS_sum]; linarith
  by_cases hSk : s ≤ 3 * k - 6
  · have hlin : s * (2 * k - 2) ≤ s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1) := by
      have m0 := Nat.mul_le_mul_left s0 hp0
      have m1 := Nat.mul_le_mul_left s1 hp1
      have m2 := Nat.mul_le_mul_left s2 hp2
      rw [hS_sum]
      have hdist : (s0 + s1 + s2) * (2 * k - 2) =
          s0 * (2 * k - 2) + s1 * (2 * k - 2) + s2 * (2 * k - 2) := by ring
      omega
    have hsq' : s * s ≤ s * (3 * k - 6) := Nat.mul_le_mul_left _ hSk
    have hid : s * (3 * k - 6) + 3 * (s * (k - 1)) + 3 * s = 3 * (s * (2 * k - 2)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have h1 : 3 * (k' + 2) - 6 = 3 * k' := by omega
      have h2 : k' + 2 - 1 = k' + 1 := by omega
      have h3 : 2 * (k' + 2) - 2 = 2 * k' + 2 := by omega
      rw [h1, h2, h3]; ring
    omega
  · have hlin2 : s * P ≤ 2 * (s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1)) := by
      have m0 := Nat.mul_le_mul_left s0 hb0
      have m1 := Nat.mul_le_mul_left s1 hb1
      have m2 := Nat.mul_le_mul_left s2 hb2
      have hid : s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1) +
          (s0 * p0 + s1 * p1 + s2 * p2) = s * P := by
        rw [hS_sum, hP_eq]; ring
      have hdist : 2 * (s0 * p0 + s1 * p1 + s2 * p2) =
          s0 * (2 * p0) + s1 * (2 * p1) + s2 * (2 * p2) := by ring
      have hdist2 : s * P = s0 * P + s1 * P + s2 * P := by rw [hS_sum]; ring
      omega
    have hSP_ge : s * (2 * s + 2) ≤ s * P := Nat.mul_le_mul_left _ hP_ge
    have h3k_le : 3 * (k - 1) ≤ 2 * s := by omega
    have hmul_le : s * (3 * (k - 1)) ≤ s * (2 * s) := Nat.mul_le_mul_left _ h3k_le
    have hid1 : 3 * (s * (2 * s + 2)) = 6 * (s * s) + 6 * s := by ring
    have hid2 : 6 * (s * (k - 1)) = 2 * (s * (3 * (k - 1))) := by ring
    have hid3 : 4 * (s * s) = 2 * (s * (2 * s)) := by ring
    omega

private lemma triPad_case2a_arith {p0 p1 p2 s T P k touch : ℕ}
    (hk2 : 2 ≤ k) (hSP : s + T = P) (hT_small : T ≤ 2 * k - 2) (h2P : 6 * k ≤ 2 * P + 6)
    (h6_touch : 6 * touch + 2 * (T * T) + 3 * P ≥ 6 * (p0 * p1 + p0 * p2 + p1 * p2))
    (hsurp : 2 * k * P + 12 * k ≤ 2 * (p0 * p1 + p0 * p2 + p1 * p2) + 5 * P + 12) :
    s * (k - 1) ≤ touch + (2 * P + 6 - 6 * k) := by
  have hT_le3 : T ≤ 3 * (k - 1) := by omega
  have hT_sq : T * T ≤ T * (3 * (k - 1)) := Nat.mul_le_mul_left _ hT_le3
  have hid_P : 6 * (s * (k - 1)) + 6 * (T * (k - 1)) + 6 * P = 6 * (k * P) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [← hSP]; ring
  have hid_T : 2 * (T * (3 * (k - 1))) = 6 * (T * (k - 1)) := by ring
  have hid_kP : 3 * (2 * k * P) = 6 * (k * P) := by ring
  omega

private lemma triPad_case2b_arith {p0 p1 p2 s T P k touch : ℕ}
    (hk2 : 2 ≤ k) (hP_eq : P = p0 + p1 + p2) (hSP : s + T = P)
    (hlarge : P ≤ 2 * s) (hT_ge : 2 * k - 1 ≤ T)
    (hb0 : p0 ≤ p1 + p2) (hb1 : p1 ≤ p0 + p2) (hb2 : p2 ≤ p0 + p1)
    (h6_touch : 6 * touch + 2 * (T * T) + 3 * P ≥ 6 * (p0 * p1 + p0 * p2 + p1 * p2)) :
    s * (k - 1) ≤ touch := by
  have hE_ge : P * P ≤ 4 * (p0 * p1 + p0 * p2 + p1 * p2) := by
    have m0 := Nat.mul_le_mul_left p0 hb0
    have m1 := Nat.mul_le_mul_left p1 hb1
    have m2 := Nat.mul_le_mul_left p2 hb2
    have hid : P * P = p0 * p0 + p1 * p1 + p2 * p2 + 2 * (p0 * p1 + p0 * p2 + p1 * p2) := by
      rw [hP_eq]; ring
    have hid2 : p0 * (p1 + p2) + p1 * (p0 + p2) + p2 * (p0 + p1) =
        2 * (p0 * p1 + p0 * p2 + p1 * p2) := by ring
    omega
  have hT_le_S : T ≤ s := by omega
  have hT3 : 3 ≤ T := by omega
  have hS_sq : T * T ≤ s * s := Nat.mul_le_mul hT_le_S hT_le_S
  have hT_lin : 3 * T ≤ T * T := Nat.mul_le_mul_right _ hT3
  have hST_k : s * (2 * (k - 1)) + s ≤ s * T := by
    have : 2 * (k - 1) + 1 ≤ T := by omega
    have hm := Nat.mul_le_mul_left s this
    have hid : s * (2 * (k - 1) + 1) = s * (2 * (k - 1)) + s := by ring
    omega
  have hidP : 3 * (P * P) = 3 * (s * s) + 6 * (s * T) + 3 * (T * T) := by rw [← hSP]; ring
  have hidS : 12 * (s * (k - 1)) = 6 * (s * (2 * (k - 1))) := by ring
  omega

/-- **Theorem 43f (relaxed-orientation surplus lower bound on odd-order complete tripartite graphs).**
Let `a, b, c ≥ 1` with `a + b + c` odd and `k ≥ 1`. Suppose the minimum degree is at least `2k`
(`2k ≤ b + c, a + c, a + b`), the reduced pad parts `p₀ = a - 1, p₁ = b - 1, p₂ = c - 1` satisfy
the triangle inequality (`2 * p_i ≤ P := a + b + c - 3`), and the total pad+donation surplus
condition `2k * P + 12k ≤ 2 * (p₀p₁ + p₀p₂ + p₁p₂) + 5 * P + 12` holds.
Then `k + 1 ≤ graphThreshold (K_{a, b, c})`. -/
theorem graphThreshold_completeTripartite_ge_of_surplus {a b c k : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hodd : ¬ 2 ∣ (a + b + c))
    (hdeg0 : 2 * k ≤ b + c) (hdeg1 : 2 * k ≤ a + c) (hdeg2 : 2 * k ≤ a + b)
    (hbal0 : 2 * (a - 1) ≤ a + b + c - 3)
    (hbal1 : 2 * (b - 1) ≤ a + b + c - 3)
    (hbal2 : 2 * (c - 1) ≤ a + b + c - 3)
    (hsurp : 2 * k * (a + b + c - 3) + 12 * k ≤
      2 * ((a - 1) * (b - 1) + (a - 1) * (c - 1) + (b - 1) * (c - 1)) +
        5 * (a + b + c - 3) + 12) :
    k + 1 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) := by
  classical
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let V := (i : Fin 3) × Fin (parts i)
  let G := completeMultipartite parts
  have hparts_pos : ∀ r : Fin 3, 0 < parts r := by
    rintro ⟨r, hr⟩; match r with | 0 => exact ha | 1 => exact hb | 2 => exact hc
  let btri : Fin 3 → V := fun r ↦ ⟨r, ⟨0, hparts_pos r⟩⟩
  have hb_adj : ∀ r : Fin 3, G.Adj (btri r) (btri (r + 1)) := by
    intro r; change r ≠ r + 1; revert r; decide
  have hpad_iff : ∀ x : V, (∀ r : Fin 3, x ≠ btri r) ↔ 1 ≤ x.2.val := by
    intro x
    constructor
    · intro h
      have hne := h x.1
      by_contra hlt; push_neg at hlt
      apply hne
      rcases x with ⟨i, ⟨v, hv⟩⟩
      dsimp at hlt
      have hv0 : v = 0 := by omega
      subst hv0; rfl
    · intro h r heq
      have hv := congrArg (fun u : V ↦ u.2.val) heq
      dsimp [btri] at hv; omega
  have hcard_part : ∀ r : Fin 3, (Finset.univ.filter fun v : V ↦ v.1 = r).card = parts r := by
    intro r
    have hbij : (Finset.univ.filter fun v : V ↦ v.1 = r).card =
        (Finset.univ : Finset (Fin (parts r))).card := by
      refine Finset.card_bij (fun v hv ↦ by
        have heq : v.1 = r := (Finset.mem_filter.mp hv).2
        exact heq ▸ v.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ h1 v₂ h2 heq
        have e1 : v₁.1 = r := (Finset.mem_filter.mp h1).2
        have e2 : v₂.1 = r := (Finset.mem_filter.mp h2).2
        rcases v₁ with ⟨i₁, x₁⟩; rcases v₂ with ⟨i₂, x₂⟩
        dsimp only at e1 e2 heq; subst e1; subst e2; simp only at heq; subst heq; rfl
      · intro x _; exact ⟨⟨r, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hV_card : Fintype.card V = a + b + c := by
    rw [Fintype.card_sigma, Fin.sum_univ_three]; simp [Fintype.card_fin, parts]
  have hG_deg : ∀ v : V, G.degree v = a + b + c - parts v.1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = Finset.univ.filter fun u : V ↦ u.1 ≠ v.1 := by
      ext u; simp [SimpleGraph.mem_neighborFinset, G, completeMultipartite, ne_comm]
    rw [hfilt]
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset V)) (p := fun u ↦ u.1 = v.1)
    rw [hcard_part v.1, Finset.card_univ, hV_card] at hsp
    change parts v.1 + (Finset.univ.filter fun u : V ↦ u.1 ≠ v.1).card = a + b + c at hsp
    omega
  have hb_deg : ∀ r : Fin 3, 2 * k ≤ G.degree (btri r) := by
    rintro ⟨r, hr⟩
    rw [hG_deg]
    match r with
    | 0 => change 2 * k ≤ a + b + c - a; omega
    | 1 => change 2 * k ≤ a + b + c - b; omega
    | 2 => change 2 * k ≤ a + b + c - c; omega
  let mate := triPadMate ha hb hc hodd hbal0 hbal1 hbal2
  have hm_pad : ∀ x, (∀ r, x ≠ btri r) → ∀ r, mate x ≠ btri r := by
    intro x hx; rw [hpad_iff] at hx ⊢
    exact (triPadMate_props ha hb hc hodd hbal0 hbal1 hbal2 x hx).1
  have hm_inv : ∀ x, (∀ r, x ≠ btri r) → mate (mate x) = x := by
    intro x hx; rw [hpad_iff] at hx
    exact (triPadMate_props ha hb hc hodd hbal0 hbal1 hbal2 x hx).2.1
  have hm_adj : ∀ x, (∀ r, x ≠ btri r) → G.Adj x (mate x) := by
    intro x hx; rw [hpad_iff] at hx
    exact (triPadMate_props ha hb hc hodd hbal0 hbal1 hbal2 x hx).2.2.symm
  apply graphThreshold_ge_of_triangle_pad_matching_cut hk btri hb_adj hb_deg mate hm_pad hm_inv hm_adj
  intro S hSP
  by_cases hk1 : k = 1
  · subst hk1; simp
  have hk2 : 2 ≤ k := by omega
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp
  set H : SimpleGraph V :=
    { Adj := fun x y ↦ (∀ r, x ≠ btri r) ∧ (∀ r, y ≠ btri r) ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  let Pset : Finset V := Finset.univ.filter fun x ↦ 1 ≤ x.2.val
  have hP_part : ∀ r : Fin 3, (Pset.filter fun x ↦ x.1 = r).card = parts r - 1 := by
    intro r
    have heq : Pset.filter (fun x ↦ x.1 = r) =
        (Finset.univ.filter fun x : V ↦ x.1 = r).erase (btri r) := by
      ext x
      simp only [Finset.mem_filter, Pset, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hr⟩
        refine ⟨?_, hr⟩
        intro h; have := congrArg (fun u : V ↦ u.2.val) h; dsimp [btri] at this; omega
      · rintro ⟨hne, hr⟩
        refine ⟨?_, hr⟩
        by_contra hlt; push_neg at hlt
        apply hne
        rcases x with ⟨i, ⟨v, hv⟩⟩
        dsimp only at hr hlt; subst hr
        have hv0 : v = 0 := by omega
        subst hv0; rfl
    have hmem : btri r ∈ (Finset.univ.filter fun x : V ↦ x.1 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [heq, Finset.card_erase_of_mem hmem, hcard_part r]
  let p0 : ℕ := a - 1
  let p1 : ℕ := b - 1
  let p2 : ℕ := c - 1
  let Pnum : ℕ := p0 + p1 + p2
  have hPnum_eq : Pnum = a + b + c - 3 := by omega
  have hPset_card : Pset.card = Pnum := by
    rw [card_eq_sum_parts_three Pset, hP_part 0, hP_part 1, hP_part 2]
  have hP_even : 2 ∣ Pnum := by
    rcases Nat.even_or_odd (a + b + c) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd ⟨m, by omega⟩ hodd
    · exact ⟨m - 1, by omega⟩
  have hS_sub : S ⊆ Pset := by
    intro x hx; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hpad_iff x).mp (hSP x hx)⟩
  let s0 := (S.filter fun x ↦ x.1 = 0).card
  let s1 := (S.filter fun x ↦ x.1 = 1).card
  let s2 := (S.filter fun x ↦ x.1 = 2).card
  have hS_sum : S.card = s0 + s1 + s2 := card_eq_sum_parts_three S
  have hs0_le : s0 ≤ p0 := by
    have := Finset.card_le_card (Finset.filter_subset_filter (fun x : V ↦ x.1 = 0) hS_sub)
    rw [hP_part 0] at this; exact this
  have hs1_le : s1 ≤ p1 := by
    have := Finset.card_le_card (Finset.filter_subset_filter (fun x : V ↦ x.1 = 1) hS_sub)
    rw [hP_part 1] at this; exact this
  have hs2_le : s2 ≤ p2 := by
    have := Finset.card_le_card (Finset.filter_subset_filter (fun x : V ↦ x.1 = 2) hS_sub)
    rw [hP_part 2] at this; exact this
  have hH_deg_pad : ∀ x : V, 1 ≤ x.2.val → H.degree x = Pnum - (parts x.1 - 1) - 1 := by
    intro x hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hx_pad : ∀ r, x ≠ btri r := (hpad_iff x).mpr hx
    have hfilt : H.neighborFinset x = (Pset.filter fun y ↦ y.1 ≠ x.1).erase (mate x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, Pset,
        Finset.mem_univ, true_and, H, G, completeMultipartite]
      rw [hpad_iff y]
      constructor
      · rintro ⟨_, hy, hne_part, hne_mate⟩; exact ⟨hne_mate, hy, hne_part.symm⟩
      · rintro ⟨hne_mate, hy, hne_part⟩; exact ⟨hx_pad, hy, hne_part.symm, hne_mate⟩
    have hm_mem : mate x ∈ Pset.filter fun y ↦ y.1 ≠ x.1 := by
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (hpad_iff (mate x)).mp (hm_pad x hx_pad)⟩,
        (hm_adj x hx_pad).symm⟩
    rw [hfilt, Finset.card_erase_of_mem hm_mem]
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card (s := Pset) (p := fun y ↦ y.1 = x.1)
    rw [hP_part x.1, hPset_card] at hsp
    change (parts x.1 - 1) + (Pset.filter fun y ↦ y.1 ≠ x.1).card = Pnum at hsp
    omega
  have hH_deg_nonpad : ∀ x : V, x.2.val = 0 → H.degree x = 0 := by
    intro x hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have := (hpad_iff x).mp hy.1
    omega
  have hA_deg_sum : ∀ A : Finset V, A ⊆ Pset →
      ∑ x ∈ A, H.degree x + A.card =
        (A.filter fun x ↦ x.1 = 0).card * (p1 + p2) +
        (A.filter fun x ↦ x.1 = 1).card * (p0 + p2) +
        (A.filter fun x ↦ x.1 = 2).card * (p0 + p1) := by
    intro A hA
    have h1 : ∀ x ∈ A, H.degree x + 1 = Pnum - (parts x.1 - 1) := by
      intro x hx
      have hx1 : 1 ≤ x.2.val := (Finset.mem_filter.mp (hA hx)).2
      rw [hH_deg_pad x hx1]
      have hge1 : 1 ≤ Pnum - (parts x.1 - 1) := by
        rcases x with ⟨⟨i, hi⟩, _⟩
        match i with | 0 | 1 | 2 => dsimp [parts, Pnum, p0, p1, p2]; omega
      omega
    have hsum1 : ∑ x ∈ A, (H.degree x + 1) = ∑ x ∈ A, (Pnum - (parts x.1 - 1)) :=
      Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    rw [hsum1]
    have hpart_A : A = ((A.filter fun x ↦ x.1 = 0) ∪ (A.filter fun x ↦ x.1 = 1)) ∪
        (A.filter fun x ↦ x.1 = 2) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      rcases x with ⟨⟨i, hi⟩, _⟩; match i with | 0 | 1 | 2 => simp [Fin.ext_iff]
    have hd01 : Disjoint (A.filter fun x ↦ x.1 = 0) (A.filter fun x ↦ x.1 = 1) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hd02 : Disjoint (A.filter fun x ↦ x.1 = 0) (A.filter fun x ↦ x.1 = 2) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hd12 : Disjoint (A.filter fun x ↦ x.1 = 1) (A.filter fun x ↦ x.1 = 2) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
    conv_lhs => rw [hpart_A]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.sum_union hd01]
    have h0 : ∑ x ∈ A.filter (fun x ↦ x.1 = 0), (Pnum - (parts x.1 - 1)) =
        (A.filter fun x ↦ x.1 = 0).card * (p1 + p2) := by
      calc ∑ x ∈ A.filter (fun x ↦ x.1 = 0), (Pnum - (parts x.1 - 1))
          = ∑ _x ∈ A.filter (fun x ↦ x.1 = 0), (p1 + p2) :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [(Finset.mem_filter.mp hx).2]; show Pnum - (a - 1) = p1 + p2; omega
        _ = (A.filter fun x ↦ x.1 = 0).card * (p1 + p2) := by rw [Finset.sum_const, smul_eq_mul]
    have h1' : ∑ x ∈ A.filter (fun x ↦ x.1 = 1), (Pnum - (parts x.1 - 1)) =
        (A.filter fun x ↦ x.1 = 1).card * (p0 + p2) := by
      calc ∑ x ∈ A.filter (fun x ↦ x.1 = 1), (Pnum - (parts x.1 - 1))
          = ∑ _x ∈ A.filter (fun x ↦ x.1 = 1), (p0 + p2) :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [(Finset.mem_filter.mp hx).2]; show Pnum - (b - 1) = p0 + p2; omega
        _ = (A.filter fun x ↦ x.1 = 1).card * (p0 + p2) := by rw [Finset.sum_const, smul_eq_mul]
    have h2' : ∑ x ∈ A.filter (fun x ↦ x.1 = 2), (Pnum - (parts x.1 - 1)) =
        (A.filter fun x ↦ x.1 = 2).card * (p0 + p1) := by
      calc ∑ x ∈ A.filter (fun x ↦ x.1 = 2), (Pnum - (parts x.1 - 1))
          = ∑ _x ∈ A.filter (fun x ↦ x.1 = 2), (p0 + p1) :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [(Finset.mem_filter.mp hx).2]; show Pnum - (c - 1) = p0 + p1; omega
        _ = (A.filter fun x ↦ x.1 = 2).card * (p0 + p1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [h0, h1', h2']
  have hS_deg_sum : ∑ x ∈ S, H.degree x + S.card =
      s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1) := hA_deg_sum S hS_sub
  -- Case split on `S.card = 1`, `2 ≤ S.card ∧ 2 * S.card < Pnum`, and `Pnum ≤ 2 * S.card`.
  by_cases hS1 : S.card = 1
  · have h_intra : ((S ×ˢ S).filter fun q ↦ H.Adj q.1 q.2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hS1
      simp only [hw, Finset.mem_singleton] at hq
      exact H.ne_of_adj hq.2 (hq.1.1.trans hq.1.2.symm)
    have ht := two_mul_touchEdges_add_intra H S
    rw [h_intra, add_zero] at ht
    have hsum_ge : ∑ x ∈ S, H.degree x ≥ 2 * k - 3 := by
      have hp0 : 2 * k - 2 ≤ p1 + p2 := by omega
      have hp1 : 2 * k - 2 ≤ p0 + p2 := by omega
      have hp2 : 2 * k - 2 ≤ p0 + p1 := by omega
      have hmin : S.card * (2 * k - 2) ≤ s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1) := by
        rw [hS_sum]
        have m0 := Nat.mul_le_mul_left s0 hp0
        have m1 := Nat.mul_le_mul_left s1 hp1
        have m2 := Nat.mul_le_mul_left s2 hp2
        have hdist : (s0 + s1 + s2) * (2 * k - 2) =
            s0 * (2 * k - 2) + s1 * (2 * k - 2) + s2 * (2 * k - 2) := by ring
        omega
      rw [hS1, one_mul] at hmin
      omega
    have : S.card * (k - 1) ≤ touchEdges H S := by rw [hS1, one_mul]; omega
    exact le_trans this (Nat.le_add_right _ _)
  by_cases hsmall : 2 * S.card < Pnum
  · -- Case 1: `2 ≤ S.card` and `2 * S.card + 2 ≤ Pnum` (no donation slots needed).
    have hS2 : 2 ≤ S.card := by omega
    have hP_ge : 2 * S.card + 2 ≤ Pnum := by rcases hP_even with ⟨q, hq⟩; omega
    have ht := two_mul_touchEdges_add_intra H S
    have hintra_le : ((S ×ˢ S).filter fun q ↦ H.Adj q.1 q.2).card ≤
        2 * (s0 * s1 + s0 * s2 + s1 * s2) := by
      rw [← card_distinct_part_pairs_three S]
      exact Finset.card_le_card fun ⟨u, v⟩ hq ↦ by
        simp only [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.2.2.1⟩
    have htouch_core : touchEdges H S + (s0 * s1 + s0 * s2 + s1 * s2) + S.card ≥
        s0 * (p1 + p2) + s1 * (p0 + p2) + s2 * (p0 + p1) := by omega
    have hbound : S.card * (k - 1) ≤ touchEdges H S :=
      triPad_case1_arith hk2 hS2 rfl hS_sum hP_ge (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) htouch_core
    exact le_trans hbound (Nat.le_add_right _ _)
  · -- Case 2: `Pnum ≤ 2 * S.card`. Let `T = Pset \ S`.
    have hlarge : Pnum ≤ 2 * S.card := by omega
    let T := Pset \ S
    let t0 := (T.filter fun x ↦ x.1 = 0).card
    let t1 := (T.filter fun x ↦ x.1 = 1).card
    let t2 := (T.filter fun x ↦ x.1 = 2).card
    have hT_card : T.card = Pnum - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, hPset_card]
    have hT_sum : T.card = t0 + t1 + t2 := card_eq_sum_parts_three T
    have ht_eq : t0 = p0 - s0 ∧ t1 = p1 - s1 ∧ t2 = p2 - s2 := by
      have hpart_t : ∀ r : Fin 3, (T.filter fun x ↦ x.1 = r).card =
          (Pset.filter fun x ↦ x.1 = r).card - (S.filter fun x ↦ x.1 = r).card := by
        intro r
        have heq : T.filter (fun x ↦ x.1 = r) =
            (Pset.filter fun x ↦ x.1 = r) \ (S.filter fun x ↦ x.1 = r) := by
          ext x; simp only [T, Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hP, hS⟩, hr⟩ ↦ ⟨⟨hP, hr⟩, fun h ↦ hS h.1⟩,
                 fun ⟨⟨hP, hr⟩, hS⟩ ↦ ⟨⟨hP, fun h ↦ hS ⟨h, hr⟩⟩, hr⟩⟩
        rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hS_sub)]
      exact ⟨by have h := hpart_t 0; rw [hP_part 0] at h; exact h,
             by have h := hpart_t 1; rw [hP_part 1] at h; exact h,
             by have h := hpart_t 2; rw [hP_part 2] at h; exact h⟩
    have hcompl := two_mul_touchEdges_add_compl H S
    have hcomp_le : ((Sᶜ ×ˢ Sᶜ).filter fun q ↦ H.Adj q.1 q.2).card ≤
        2 * (t0 * t1 + t0 * t2 + t1 * t2) := by
      rw [← card_distinct_part_pairs_three T]
      exact Finset.card_le_card fun ⟨u, v⟩ hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, T, Finset.mem_sdiff,
          Pset, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨⟨⟨(hpad_iff u).mp hq.2.1, hq.1.1⟩, ⟨(hpad_iff v).mp hq.2.2.1, hq.1.2⟩⟩, hq.2.2.2.1⟩
    have htot_deg : ∑ v : V, H.degree v + Pnum = 2 * (p0 * p1 + p0 * p2 + p1 * p2) := by
      have hsplit : ∑ v : V, H.degree v = ∑ v ∈ Pset, H.degree v := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Pset)
        intro x _ hnot
        have hx0 : x.2.val = 0 := by
          simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
        exact hH_deg_nonpad x hx0
      rw [hsplit, ← hPset_card, hA_deg_sum Pset Finset.Subset.rfl, hP_part 0, hP_part 1, hP_part 2]
      change p0 * (p1 + p2) + p1 * (p0 + p2) + p2 * (p0 + p1) = _
      ring
    have hcs_T : 3 * (t0 * t1 + t0 * t2 + t1 * t2) ≤ T.card * T.card :=
      three_mul_sym2_le_sq hT_sum
    have h6_touch : 6 * touchEdges H S + 2 * (T.card * T.card) + 3 * Pnum ≥
        6 * (p0 * p1 + p0 * p2 + p1 * p2) := by omega
    have hS_le_P : S.card ≤ Pnum := by rw [← hPset_card]; exact Finset.card_le_card hS_sub
    by_cases hT_small : T.card ≤ 2 * k - 2
    · -- Subcase 2a: `T.card ≤ 2 * k - 2`: every donation source reaches its full capacity `c_r`!
      refine le_trans (triPad_case2a_arith hk2 (by omega) hT_small (by omega) h6_touch
        (by rwa [← hPnum_eq] at hsurp)) (Nat.add_le_add_left ?_ _)
      have hterm : ∀ r : Fin 3, G.degree (btri r) - 2 * k ≤
          min (G.degree (btri r) - 2 * k) (S.filter fun x ↦ G.Adj (btri r) x).card := by
        intro r
        apply le_min le_rfl
        have hsp := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ x.1 = r)
        have hsame : (S.filter fun x ↦ G.Adj (btri r) x) = S.filter (fun x ↦ ¬ x.1 = r) := by
          ext x; simp only [Finset.mem_filter, G, completeMultipartite, btri, ne_comm]
        have hfilt : (S.filter fun x ↦ ¬ x.1 = r).card = S.card - (S.filter fun x ↦ x.1 = r).card :=
          Nat.eq_sub_of_add_eq' hsp
        rw [hsame, hfilt, hG_deg (btri r)]
        have hs0_ok : a + b + c - a - 2 * k ≤ S.card - s0 := by
          clear hA_deg_sum hS_deg_sum hH_deg_pad hH_deg_nonpad hcompl hcomp_le htot_deg hcs_T h6_touch hsurp
          omega
        have hs1_ok : a + b + c - b - 2 * k ≤ S.card - s1 := by
          clear hA_deg_sum hS_deg_sum hH_deg_pad hH_deg_nonpad hcompl hcomp_le htot_deg hcs_T h6_touch hsurp
          omega
        have hs2_ok : a + b + c - c - 2 * k ≤ S.card - s2 := by
          clear hA_deg_sum hS_deg_sum hH_deg_pad hH_deg_nonpad hcompl hcomp_le htot_deg hcs_T h6_touch hsurp
          omega
        rcases r with ⟨r, hr⟩
        match r with
        | 0 => exact hs0_ok
        | 1 => exact hs1_ok
        | 2 => exact hs2_ok
      calc 2 * Pnum + 6 - 6 * k
          = ∑ r : Fin 3, (G.degree (btri r) - 2 * k) := by
            rw [Fin.sum_univ_three, hG_deg (btri 0), hG_deg (btri 1), hG_deg (btri 2)]
            clear hA_deg_sum hS_deg_sum hH_deg_pad hH_deg_nonpad hcompl hcomp_le htot_deg hcs_T h6_touch hsurp
            change 2 * Pnum + 6 - 6 * k =
              (a + b + c - a - 2 * k) + (a + b + c - b - 2 * k) + (a + b + c - c - 2 * k)
            omega
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hterm r
    · -- Subcase 2b: `2 * k - 1 ≤ T.card` (zero donation slots needed!).
      have hbound : S.card * (k - 1) ≤ touchEdges H S :=
        triPad_case2b_arith hk2 rfl (by omega) hlarge (by omega) (by omega) (by omega) (by omega)
          h6_touch
      exact le_trans hbound (Nat.le_add_right _ _)

end CompleteTripartiteSurplus

section CompleteTripartiteClassification

private lemma tri_mono_ro {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a₁ | 1 => b₁ | _ => c₁)) ≤
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a₂ | 1 => b₂ | _ => c₂)) := by
  let p₁ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a₁ | 1 => b₁ | _ => c₁
  let p₂ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a₂ | 1 => b₂ | _ => c₂
  have hle : ∀ i : Fin 3, p₁ i ≤ p₂ i := by
    rintro ⟨i, hi⟩; match i with | 0 => exact ha | 1 => exact hb | 2 => exact hc
  let f : ((i : Fin 3) × Fin (p₁ i)) → ((i : Fin 3) × Fin (p₂ i)) :=
    fun v ↦ ⟨v.1, ⟨v.2.val, Nat.lt_of_lt_of_le v.2.isLt (hle v.1)⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, ⟨v₁, hv₁⟩⟩ ⟨i₂, ⟨v₂, hv₂⟩⟩ h
    have hi : i₁ = i₂ := (Sigma.mk.inj h).1
    subst hi
    have hv : v₁ = v₂ := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
    subst hv; rfl
  exact graphThreshold_le (graphThreshold_spec (completeMultipartite p₂)).1
    ((graphThreshold_spec (completeMultipartite p₂)).2.of_injective f hf_inj fun _ _ hadj ↦ hadj)

private lemma tri_swap_bc_ro (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => c | _ => b)) := by
  let p₁ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let p₂ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => c | _ => b
  let swap : Fin 3 → Fin 3 := fun i ↦ match i.val with | 0 => 0 | 1 => 2 | _ => 1
  have hswap_inj : Function.Injective swap := by decide
  have hswap_eq : ∀ i : Fin 3, p₁ i = p₂ (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  have hswap_eq' : ∀ i : Fin 3, p₂ i = p₁ (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  let fwd : ((i : Fin 3) × Fin (p₁ i)) → ((i : Fin 3) × Fin (p₂ i)) :=
    fun v ↦ ⟨swap v.1, (hswap_eq v.1) ▸ v.2⟩
  let bwd : ((i : Fin 3) × Fin (p₂ i)) → ((i : Fin 3) × Fin (p₁ i)) :=
    fun v ↦ ⟨swap v.1, (hswap_eq' v.1) ▸ v.2⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (Sigma.mk.inj h).1
    subst hi
    have hx : x₁ = x₂ := by
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      dsimp [fwd] at h2
      rcases i₁ with ⟨i₁, hi₁⟩; match i₁ with | 0 | 1 | 2 => exact h2
    subst hx; rfl
  have hbwd_inj : Function.Injective bwd := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (Sigma.mk.inj h).1
    subst hi
    have hx : x₁ = x₂ := by
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      dsimp [bwd] at h2
      rcases i₁ with ⟨i₁, hi₁⟩; match i₁ with | 0 | 1 | 2 => exact h2
    subst hx; rfl
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite p₂)).1
      ((graphThreshold_spec (completeMultipartite p₂)).2.of_injective fwd hfwd_inj
        fun u v hadj ↦ hswap_inj.ne hadj)
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite p₁)).1
      ((graphThreshold_spec (completeMultipartite p₁)).2.of_injective bwd hbwd_inj
        fun u v hadj ↦ hswap_inj.ne hadj)

private lemma tri_swap_ab_ro (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => b | 1 => a | _ => c)) := by
  let p₁ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let p₂ : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => b | 1 => a | _ => c
  let swap : Fin 3 → Fin 3 := fun i ↦ match i.val with | 0 => 1 | 1 => 0 | _ => 2
  have hswap_inj : Function.Injective swap := by decide
  have hswap_eq : ∀ i : Fin 3, p₁ i = p₂ (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  have hswap_eq' : ∀ i : Fin 3, p₂ i = p₁ (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  let fwd : ((i : Fin 3) × Fin (p₁ i)) → ((i : Fin 3) × Fin (p₂ i)) :=
    fun v ↦ ⟨swap v.1, (hswap_eq v.1) ▸ v.2⟩
  let bwd : ((i : Fin 3) × Fin (p₂ i)) → ((i : Fin 3) × Fin (p₁ i)) :=
    fun v ↦ ⟨swap v.1, (hswap_eq' v.1) ▸ v.2⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (Sigma.mk.inj h).1
    subst hi
    have hx : x₁ = x₂ := by
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      dsimp [fwd] at h2
      rcases i₁ with ⟨i₁, hi₁⟩; match i₁ with | 0 | 1 | 2 => exact h2
    subst hx; rfl
  have hbwd_inj : Function.Injective bwd := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (Sigma.mk.inj h).1
    subst hi
    have hx : x₁ = x₂ := by
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      dsimp [bwd] at h2
      rcases i₁ with ⟨i₁, hi₁⟩; match i₁ with | 0 | 1 | 2 => exact h2
    subst hx; rfl
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite p₂)).1
      ((graphThreshold_spec (completeMultipartite p₂)).2.of_injective fwd hfwd_inj
        fun u v hadj ↦ hswap_inj.ne hadj)
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite p₁)).1
      ((graphThreshold_spec (completeMultipartite p₁)).2.of_injective bwd hbwd_inj
        fun u v hadj ↦ hswap_inj.ne hadj)

private lemma tri_even_sum_odd_c_eq {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (heven_ab : 2 ∣ (a + b)) (hodd_c : ¬ 2 ∣ c)
    (hcond : (a < b ∧ b < c) ∨ (a = b ∧ a + 2 ≤ c) ∨ (a + 4 ≤ b ∧ b = c) ∨
      (a = 4 ∧ b = 4 ∧ c = 5)) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) = (a + b + 2) / 2 := by
  by_cases hlarge : a + b - 1 ≤ c
  · exact graphThreshold_completeTripartite_eq_of_large_third ha (by omega)
      (by rcases heven_ab with ⟨q, hq⟩; omega)
  · apply le_antisymm (graphThreshold_completeTripartite_le_sum a b c)
    rcases heven_ab with ⟨k, hkab⟩
    have hk : 1 ≤ k := by omega
    have hodd : ¬ 2 ∣ (a + b + c) := by
      rintro ⟨m, hm⟩; exact hodd_c ⟨m - k, by omega⟩
    have hsurp : 2 * k * (a + b + c - 3) + 12 * k ≤
        2 * ((a - 1) * (b - 1) + (a - 1) * (c - 1) + (b - 1) * (c - 1)) +
          5 * (a + b + c - 3) + 12 := by
      have hba : a ≤ b := hab
      have hcb : b ≤ c := hbc
      zify [ha, show 1 ≤ b by omega, show 1 ≤ c by omega,
        show 3 ≤ a + b + c by omega] at hkab hba hcb hlarge ⊢
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have he : (a : ℤ) + 2 ≤ b := by
          have : a + 2 ≤ b := by omega
          exact_mod_cast this
        have hd : (b : ℤ) + 1 ≤ c := by exact_mod_cast h2
        have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
        nlinarith
      · subst h1
        have hd : (a : ℤ) + 2 ≤ c := by exact_mod_cast h2
        have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
        nlinarith
      · subst h2
        have he : (a : ℤ) + 4 ≤ b := by exact_mod_cast h1
        have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
        nlinarith
      · subst h1; subst h2; subst h3; norm_num at hkab ⊢; linarith
    have hge := graphThreshold_completeTripartite_ge_of_surplus (a := a) (b := b) (c := c) (k := k)
      ha (by omega) (by omega) hk hodd (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hsurp
    have harith : k + 1 = (a + b + 2) / 2 := by omega
    rwa [harith] at hge

/-- **Theorem 43g (exact classification of complete tripartite graphs outside seven 1-parameter diagonal lines).**
For EVERY ordered triple `1 ≤ a ≤ b ≤ c`, unless `(a, b, c)` belongs to one of the seven
1-parameter diagonal families
- `K_{a, a, a}` or `K_{a, a, a + 1}` with `a ≥ 5` odd,
- `K_{a, a, a + 1}` or `K_{a, a, a + 2}` with `a ≥ 6` even,
- `K_{a, a + 1, a + 1}` with `a ≥ 6` even,
- `K_{a, a + 2, a + 2}` or `K_{a, a + 2, a + 3}` with `a ≥ 3` odd,
the exact stability threshold is
`graphThreshold (K_{a, b, c}) = if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_eq_except_seven_lines {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hL1 : ¬ (¬ 2 ∣ a ∧ 5 ≤ a ∧ b = a ∧ (c = a ∨ c = a + 1)))
    (hL2 : ¬ (2 ∣ a ∧ 6 ≤ a ∧ b = a ∧ (c = a + 1 ∨ c = a + 2)))
    (hL3 : ¬ (2 ∣ a ∧ 6 ≤ a ∧ b = a + 1 ∧ c = a + 1))
    (hL4 : ¬ (¬ 2 ∣ a ∧ 3 ≤ a ∧ b = a + 2 ∧ (c = a + 2 ∨ c = a + 3))) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
      if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2 := by
  by_cases hdiag : 2 ∣ a ∧ 2 ∣ b ∧ b = c
  · rw [if_pos hdiag]
    rcases hdiag with ⟨⟨r, rfl⟩, ⟨m, rfl⟩, rfl⟩
    have heq := graphThreshold_completeTripartite_even_diag_eq (r := r) (m := m) (by omega) (by omega)
    have harith : (2 * r + 2 * m) / 2 = r + m := by omega
    rwa [harith]
  · rw [if_neg hdiag]
    -- Case `a = 1`: Theorem 39.
    by_cases ha1 : a = 1
    · subst ha1
      have h1 := graphThreshold_completeTripartite_one_eq (b := b) (c := c) (by omega) (by omega)
      rw [min_eq_left hbc] at h1
      have harith : (b + 3) / 2 = (1 + b + 2) / 2 := by omega
      rwa [harith] at h1
    -- Case `a = 2`: Theorem 41.
    by_cases ha2 : a = 2
    · subst ha2
      have h2 := graphThreshold_completeTripartite_two_eq_all (b := b) (c := c) (by omega) hbc
      have hneg : ¬ (b = c ∧ 2 ∣ b) := fun ⟨heq, hd⟩ ↦ hdiag ⟨⟨1, rfl⟩, hd, heq⟩
      rw [if_neg hneg] at h2
      have harith : (b + 4) / 2 = (2 + b + 2) / 2 := by omega
      rwa [harith] at h2
    -- Case `a + b` odd:
    by_cases hab_odd : ¬ 2 ∣ (a + b)
    · by_cases hc_ok : 2 ∣ c ∨ b < c
      · exact graphThreshold_completeTripartite_eq_of_odd_sum ha hab hbc hab_odd hc_ok
      · -- Remaining odd-sum case: `b = c` odd, so `a` is even (`a = 2r ≥ 4`), `b = c = 2m + 1`.
        have hbc_eq : b = c := by omega
        have hodd_c : ¬ 2 ∣ c := fun h ↦ hc_ok (Or.inl h)
        have ha_even : 2 ∣ a := by
          rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r, by omega⟩
          · rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
            · exact absurd ⟨m, by omega⟩ hodd_c
            · exact absurd ⟨r + m + 1, by omega⟩ hab_odd
        -- Use monotonicity from `(a, b - 1, c)` (which has even sum `a + (b - 1)` and odd `c`).
        apply le_antisymm (graphThreshold_completeTripartite_le_sum a b c)
        have hsub := tri_mono_ro (a₁ := a) (b₁ := b - 1) (c₁ := c)
          (a₂ := a) (b₂ := b) (c₂ := c) le_rfl (by omega) le_rfl
        have hab1_even : 2 ∣ (a + (b - 1)) := by
          rcases ha_even with ⟨r, hr⟩
          rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact absurd ⟨m, by omega⟩ hodd_c
          · exact ⟨r + m, by omega⟩
        have hcond : (a < b - 1 ∧ b - 1 < c) ∨ (a = b - 1 ∧ a + 2 ≤ c) ∨
            (a + 4 ≤ b - 1 ∧ b - 1 = c) ∨ (a = 4 ∧ b - 1 = 4 ∧ c = 5) := by
          by_cases hlt : a < b - 1
          · exact Or.inl ⟨hlt, by omega⟩
          · have hab1 : b = a + 1 := by omega
            have ha4 : a = 4 := by
              by_contra hne
              have ha6 : 6 ≤ a := by rcases ha_even with ⟨r, hr⟩; omega
              exact hL3 ⟨ha_even, ha6, hab1, by omega⟩
            exact Or.inr (Or.inr (Or.inr ⟨ha4, by omega, by omega⟩))
        have heq := tri_even_sum_odd_c_eq (a := a) (b := b - 1) (c := c)
          ha (by omega) (by omega) hab1_even hodd_c hcond
        rw [heq] at hsub
        have harith : (a + (b - 1) + 2) / 2 = (a + b + 2) / 2 := by
          rcases ha_even with ⟨r, hr⟩
          rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact absurd ⟨m, by omega⟩ hodd_c
          · omega
        rwa [harith] at hsub
    -- Case `a + b` even (and `a ≥ 3`, not even diagonal `2 ∣ a ∧ 2 ∣ b ∧ b = c`):
    · have hab_even : 2 ∣ (a + b) := by
        rcases Nat.even_or_odd (a + b) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q, by omega⟩
        · exact absurd (fun ⟨m, hm⟩ ↦ by omega) hab_odd
      -- Special case `a = 3, b = 3`: Theorem 34 (`K_{3,3,3} = 4`) gives `K_{3,3,c} = 4` for all `c ≥ 3`!
      by_cases ha3b3 : a = 3 ∧ b = 3
      · rcases ha3b3 with ⟨rfl, rfl⟩
        apply le_antisymm (graphThreshold_completeTripartite_le_sum 3 3 c)
        exact four_le_graphThreshold_completeTripartite_of_ge_three (by omega) (by omega) (by omega)
      -- Split on whether `c` is odd or even.
      by_cases hc_odd : ¬ 2 ∣ c
      · -- `a + b` even and `c` odd: directly apply `tri_even_sum_odd_c_eq`!
        refine tri_even_sum_odd_c_eq ha hab hbc hab_even hc_odd ?_
        by_cases hlt_ab : a < b
        · by_cases hlt_bc : b < c
          · exact Or.inl ⟨hlt_ab, hlt_bc⟩
          · have hbc_eq : b = c := by omega
            have ha_odd : ¬ 2 ∣ a := by
              intro ⟨r, hr⟩
              rcases hab_even with ⟨q, hq⟩
              exact hc_odd ⟨q - r, by omega⟩
            have hge4 : a + 4 ≤ b := by
              by_contra hlt4
              have hb_eq : b = a + 2 := by
                rcases hab_even with ⟨q, hq⟩; omega
              exact hL4 ⟨ha_odd, by omega, hb_eq, Or.inl (by omega)⟩
            exact Or.inr (Or.inr (Or.inl ⟨hge4, hbc_eq⟩))
        · have hab_eq : a = b := by omega
          by_cases ha4c5 : a = 4 ∧ c = 5
          · exact Or.inr (Or.inr (Or.inr ⟨ha4c5.1, by omega, ha4c5.2⟩))
          · refine Or.inr (Or.inl ⟨hab_eq, ?_⟩)
            by_contra hlt2
            by_cases ha_even : 2 ∣ a
            · have hc_eq : c = a + 1 := by rcases ha_even with ⟨r, hr⟩; omega
              have ha6 : 6 ≤ a := by rcases ha_even with ⟨r, hr⟩; omega
              exact hL2 ⟨ha_even, ha6, hab_eq.symm, Or.inl hc_eq⟩
            · have hc_eq : c = a := by
                rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
                · exact absurd ⟨r, by omega⟩ ha_even
                · rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
                  · exact absurd ⟨m, by omega⟩ hc_odd
                  · omega
              have ha5 : 5 ≤ a := by
                rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
                · exact absurd ⟨r, by omega⟩ ha_even
                · omega
              exact hL1 ⟨ha_even, ha5, hab_eq.symm, Or.inl hc_eq⟩
      · -- `a + b` even and `c` even: since not even diagonal (`2 ∣ a ∧ 2 ∣ b ∧ b = c`),
        -- we must have `b < c`! Apply monotonicity from `(a, b, c - 1)` (which has odd `c - 1`).
        have hc_even : 2 ∣ c := by
          rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨m, by omega⟩
          · exact absurd (fun ⟨q, hq⟩ ↦ by omega) hc_odd
        have hlt_bc : b < c := by
          by_contra hge
          have hbc_eq : b = c := by omega
          have hb_even : 2 ∣ b := by rwa [hbc_eq]
          have ha_even : 2 ∣ a := by
            rcases hab_even with ⟨q, hq⟩; rcases hb_even with ⟨m, hm⟩; exact ⟨q - m, by omega⟩
          exact hdiag ⟨ha_even, hb_even, hbc_eq⟩
        have hc1_odd : ¬ 2 ∣ (c - 1) := by
          rcases hc_even with ⟨m, hm⟩; rintro ⟨q, hq⟩; omega
        apply le_antisymm (graphThreshold_completeTripartite_le_sum a b c)
        have hsub := tri_mono_ro (a₁ := a) (b₁ := b) (c₁ := c - 1)
          (a₂ := a) (b₂ := b) (c₂ := c) le_rfl le_rfl (by omega)
        have hcond : (a < b ∧ b < c - 1) ∨ (a = b ∧ a + 2 ≤ c - 1) ∨
            (a + 4 ≤ b ∧ b = c - 1) ∨ (a = 4 ∧ b = 4 ∧ c - 1 = 5) := by
          by_cases hlt_ab : a < b
          · by_cases hlt_bc1 : b < c - 1
            · exact Or.inl ⟨hlt_ab, hlt_bc1⟩
            · have hc_eq : c = b + 1 := by omega
              have ha_odd : ¬ 2 ∣ a := by
                intro ⟨r, hr⟩
                rcases hab_even with ⟨q, hq⟩
                rcases hc_even with ⟨m, hm⟩
                omega
              have hge4 : a + 4 ≤ b := by
                by_contra hlt4
                have hb_eq : b = a + 2 := by rcases hab_even with ⟨q, hq⟩; omega
                exact hL4 ⟨ha_odd, by omega, hb_eq, Or.inr (by omega)⟩
              exact Or.inr (Or.inr (Or.inl ⟨hge4, by omega⟩))
          · have hab_eq : a = b := by omega
            by_cases ha4c6 : a = 4 ∧ c = 6
            · exact Or.inr (Or.inr (Or.inr ⟨ha4c6.1, by omega, by omega⟩))
            · refine Or.inr (Or.inl ⟨hab_eq, ?_⟩)
              by_contra hlt2
              by_cases ha_even : 2 ∣ a
              · have hc_eq : c = a + 2 := by rcases ha_even with ⟨r, hr⟩; rcases hc_even with ⟨m, hm⟩; omega
                have ha6 : 6 ≤ a := by rcases ha_even with ⟨r, hr⟩; omega
                exact hL2 ⟨ha_even, ha6, hab_eq.symm, Or.inr hc_eq⟩
              · have hc_eq : c = a + 1 := by
                  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
                  · exact absurd ⟨r, by omega⟩ ha_even
                  · rcases hc_even with ⟨m, hm⟩; omega
                have ha5 : 5 ≤ a := by
                  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
                  · exact absurd ⟨r, by omega⟩ ha_even
                  · omega
                exact hL1 ⟨ha_even, ha5, hab_eq.symm, Or.inr hc_eq⟩
        have heq := tri_even_sum_odd_c_eq (a := a) (b := b) (c := c - 1)
          ha hab (by omega) hab_even hc1_odd hcond
        rwa [heq] at hsub

/-- **Theorem 43h (exact threshold of every complete tripartite graph with spread `c - a ≥ 4`).**
For ALL `1 ≤ a ≤ b ≤ c` with `a + 4 ≤ c`,
`graphThreshold (K_{a, b, c}) = if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_eq_of_spread_ge_four {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hspread : a + 4 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
      if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2 :=
  graphThreshold_completeTripartite_eq_except_seven_lines ha hab hbc
    (by omega) (by omega) (by omega) (by omega)

/-- **Theorem 43i (complete exact classification of `K_{4, b, c}` for all `b, c ≥ 3`).**
For ALL `3 ≤ b` and `3 ≤ c`,
`graphThreshold (K_{4, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 2 else min b c / 2 + 3`.
(Together with Theorems 39 and 41 for `b ≤ 2` or `c ≤ 2`, this settles the entire two-parameter
family `K_{4, b, c}` for every `b, c ≥ 1` with zero remaining exceptions.) -/
theorem graphThreshold_completeTripartite_four_eq {b c : ℕ} (hb : 3 ≤ b) (hc : 3 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 4 | 1 => b | _ => c)) =
      if b = c ∧ 2 ∣ b then b / 2 + 2 else min b c / 2 + 3 := by
  have hord : ∀ b' c' : ℕ, 3 ≤ b' → b' ≤ c' →
      graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 4 | 1 => b' | _ => c')) =
        if b' = c' ∧ 2 ∣ b' then b' / 2 + 2 else b' / 2 + 3 := by
    intro b' c' hb' hbc'
    by_cases hb3 : b' = 3
    · subst hb3
      have hneg : ¬ (3 = c' ∧ 2 ∣ 3) := fun ⟨_, hd⟩ ↦ by rcases hd with ⟨q, hq⟩; omega
      rw [if_neg hneg]
      rw [tri_swap_ab_ro 4 3 c']
      by_cases hc3 : c' = 3
      · subst hc3
        rw [tri_swap_bc_ro 3 4 3]
        have h := graphThreshold_completeTripartite_eq_except_seven_lines
          (a := 3) (b := 3) (c := 4) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        rw [h]; simp
      · have h := graphThreshold_completeTripartite_eq_except_seven_lines
          (a := 3) (b := 4) (c := c') (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        rw [h]; simp
    · have hb4 : 4 ≤ b' := by omega
      have h := graphThreshold_completeTripartite_eq_except_seven_lines
        (a := 4) (b := b') (c := c') (by omega) hb4 hbc'
        (by omega) (by omega) (by omega) (by omega)
      rw [h]
      by_cases hd : b' = c' ∧ 2 ∣ b'
      · have hd' : 2 ∣ 4 ∧ 2 ∣ b' ∧ b' = c' := ⟨⟨2, rfl⟩, hd.2, hd.1⟩
        rw [if_pos hd', if_pos hd]; omega
      · have hd' : ¬ (2 ∣ 4 ∧ 2 ∣ b' ∧ b' = c') := fun ⟨_, h1, h2⟩ ↦ hd ⟨h2, h1⟩
        rw [if_neg hd', if_neg hd]; omega
  by_cases hbc : b ≤ c
  · rw [hord b c hb hbc, min_eq_left hbc]
  · rw [tri_swap_bc_ro 4 b c, hord c b hc (by omega), min_eq_right (by omega)]
    have h1 : ¬ (c = b ∧ 2 ∣ c) := fun ⟨heq, _⟩ ↦ by omega
    have h2 : ¬ (b = c ∧ 2 ∣ b) := fun ⟨heq, _⟩ ↦ by omega
    rw [if_neg h1, if_neg h2]

/-- **Theorem 43j (exact threshold of `K_{3, b, c}` for all `3 ≤ b ≤ c` except `K_{3,5,5}` and `K_{3,5,6}`).**
For every `3 ≤ b ≤ c` with `(b, c) ≠ (5, 5)` and `(b, c) ≠ (5, 6)`,
`graphThreshold (K_{3, b, c}) = (b + 5) / 2`. -/
theorem graphThreshold_completeTripartite_three_eq_of_ne {b c : ℕ}
    (hb : 3 ≤ b) (hbc : b ≤ c) (hne55 : ¬ (b = 5 ∧ c = 5)) (hne56 : ¬ (b = 5 ∧ c = 6)) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => b | _ => c)) = (b + 5) / 2 := by
  have h := graphThreshold_completeTripartite_eq_except_seven_lines
    (a := 3) (b := b) (c := c) (by omega) hb hbc
    (by omega) (by omega) (by omega) (by rintro ⟨_, _, rfl, rfl | rfl⟩; exact hne55 ⟨rfl, rfl⟩; exact hne56 ⟨rfl, rfl⟩)
  have hneg : ¬ (2 ∣ 3 ∧ 2 ∣ b ∧ b = c) := fun ⟨⟨q, hq⟩, _⟩ ↦ by omega
  rw [h, if_neg hneg]
  have harith : (3 + b + 2) / 2 = (b + 5) / 2 := by omega
  exact harith

/-- **Theorem 43k (exact threshold on the odd-sum diagonal `K_{2r, 2m+1, 2m+1}`).**
For every `1 ≤ r ≤ m` with `r < m ∨ r ≤ 2`,
`graphThreshold (K_{2r, 2m+1, 2m+1}) = r + m + 1`.
This settles the entire odd-sum diagonal family except the single 1-parameter line `K_{2m, 2m+1, 2m+1}`
(`m ≥ 3`). -/
theorem graphThreshold_completeTripartite_odd_sum_diag_eq {r m : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hcond : r < m ∨ r ≤ 2) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r | 1 => 2 * m + 1 | _ => 2 * m + 1)) = r + m + 1 := by
  have h := graphThreshold_completeTripartite_eq_except_seven_lines
    (a := 2 * r) (b := 2 * m + 1) (c := 2 * m + 1) (by omega) (by omega) le_rfl
    (by rintro ⟨hodd, _⟩; exact hodd ⟨r, rfl⟩)
    (by omega)
    (by rintro ⟨_, h6, hbm, _⟩; omega)
    (by rintro ⟨hodd, _⟩; exact hodd ⟨r, rfl⟩)
  have hneg : ¬ (2 ∣ 2 * r ∧ 2 ∣ (2 * m + 1) ∧ 2 * m + 1 = 2 * m + 1) :=
    fun ⟨_, ⟨q, hq⟩, _⟩ ↦ by omega
  rw [h, if_neg hneg]
  omega

/-- **Theorem 43l (exact threshold on the odd-odd diagonal `K_{2r+1, 2m+1, 2m+1}`).**
For every `1 ≤ r` and `r + 2 ≤ m`,
`graphThreshold (K_{2r+1, 2m+1, 2m+1}) = r + m + 2`.
This settles the entire even-sum odd-odd diagonal except `K_{2r+1, 2r+3, 2r+3}` and `K_{2r+1, 2r+1, 2r+1}`. -/
theorem graphThreshold_completeTripartite_even_sum_odd_diag_eq {r m : ℕ}
    (hr : 1 ≤ r) (hrm : r + 2 ≤ m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r + 1 | 1 => 2 * m + 1 | _ => 2 * m + 1)) = r + m + 2 := by
  have h := graphThreshold_completeTripartite_eq_except_seven_lines
    (a := 2 * r + 1) (b := 2 * m + 1) (c := 2 * m + 1) (by omega) (by omega) le_rfl
    (by omega) (by omega) (by omega) (by omega)
  have hneg : ¬ (2 ∣ (2 * r + 1) ∧ 2 ∣ (2 * m + 1) ∧ 2 * m + 1 = 2 * m + 1) :=
    fun ⟨⟨q, hq⟩, _⟩ ↦ by omega
  rw [h, if_neg hneg]
  omega

end CompleteTripartiteClassification

end Roommates
