import Convergence.Defs
import Convergence.FragmentGenCore

/-!
# Roommates Fragment Definitions and Bipartite Agreement

Defines strict fragments and guarded co-singleton fragments on arbitrary finite simple graphs
(complete or incomplete strict preference lists, bipartite or non-bipartite), and proves
equivalence with `FragmentGen.HasGeneralizedFragment` on every 2-colored graph.
-/

namespace Roommates.Convergence.RoommatesAny

open Roommates Roommates.Convergence

section Definitions

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Strict roommates fragment `S` induced by a whole-market `1`-stable matching `μ`:
a nonempty proper union of matched pairs of `μ` such that every agent in `S` strictly prefers
its `μ`-partner to every acceptable neighbor outside `S`. -/
structure IsStrictRoommatesFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  nonempty : S.Nonempty
  proper_matched : ∃ y : α, μ.val y ≠ y ∧ y ∉ S
  maps_closed : ∀ x ∈ S, μ.val x ≠ x ∧ μ.val x ∈ S
  dom : ∀ x ∈ S, ∀ y : α, G.Adj x y → y ∉ S → p.rank x (μ.val x) < p.rank x y

/-- `S` is a strict roommates fragment if some `1`-stable matching induces it. -/
def IsStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  ∃ μ : Matching α, IsStrictRoommatesFragmentInducedBy G p S μ

/-- A set `S` is trivial if all `1`-stable matchings agree on `S`. -/
def IsTrivialRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
    ∀ x ∈ S, μ₁.val x = μ₂.val x

/-- Non-trivial strict roommates fragment: a strict fragment on which not all `1`-stable
matchings agree. -/
def IsNontrivialStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  IsStrictRoommatesFragment G p S ∧ ¬ IsTrivialRoommatesFragment G p S

/-- Existence of a non-trivial strict roommates fragment. -/
def HasNontrivialStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ S : Finset α, IsNontrivialStrictRoommatesFragment G p S

/-- Guarded co-singleton roommates fragment of a `1`-stable matching `μ` on any graph `G`:
a matched pair `{a, b}` of `μ` (with another matched vertex of `μ` outside `{a, b}`) together with
guards `uA` (either `uA = a` or a `μ`-unmatched neighbor of `a`) and `uB` (either `uB = b` or a
`μ`-unmatched neighbor of `b`) blocking other matched agents from poaching `a` or `b`, and
satisfying triangle stability against `uA`–`b` and `uB`–`a` escapes. Note (not in Lean in
this file): the field `guards_ne` is implied by the remaining fields. -/
structure IsGuardedRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) (a b uA uB : α) : Prop where
  stable : IsKStable G p.rank 1 μ
  ne_pair : a ≠ b
  matched : μ.val a = b
  other_matched : ∃ x : α, μ.val x ≠ x ∧ x ≠ a ∧ x ≠ b
  uA_guard : uA = a ∨ (μ.val uA = uA ∧ G.Adj a uA)
  uB_guard : uB = b ∨ (μ.val uB = uB ∧ G.Adj b uB)
  guards_ne : uA ≠ a → uB ≠ b → uA ≠ uB
  a_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x a →
    p.rank x a < p.rank x (μ.val x) → uA ≠ a ∧ p.rank a uA < p.rank a x
  b_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x b →
    p.rank x b < p.rank x (μ.val x) → uB ≠ b ∧ p.rank b uB < p.rank b x
  uA_tri : uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a →
    uB ≠ b ∧ p.rank b uB < p.rank b uA
  uB_tri : uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b →
    uA ≠ a ∧ p.rank a uA < p.rank a uB

/-- Existence of a non-trivial guarded co-singleton roommates fragment. -/
def HasNontrivialGuardedRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ : Matching α, ∃ a b uA uB : α,
    IsGuardedRoommatesFragment G p μ a b uA uB ∧
    IsKStable G p.rank 1 μ₂ ∧
    ∃ x : α, μ.val x ≠ x ∧ x ≠ a ∧ x ≠ b ∧ μ₂.val x ≠ μ.val x

/-- Roommates fragment obstruction condition for arbitrary finite simple graphs. -/
def HasRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  HasNontrivialStrictRoommatesFragment G p ∨ HasNontrivialGuardedRoommatesFragment G p

omit [DecidableEq α] in
theorem IsGuardedRoommatesFragment.symm {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (h : IsGuardedRoommatesFragment G p μ a b uA uB) :
    IsGuardedRoommatesFragment G p μ b a uB uA where
  stable := h.stable
  ne_pair := h.ne_pair.symm
  matched := by rw [← h.matched, μ.2 a]
  other_matched := by rcases h.other_matched with ⟨x, hm, hxa, hxb⟩; exact ⟨x, hm, hxb, hxa⟩
  uA_guard := h.uB_guard
  uB_guard := h.uA_guard
  guards_ne := fun hb ha => (h.guards_ne ha hb).symm
  a_guarded := fun x hm hxb hxa hadj hlt => h.b_guarded x hm hxa hxb hadj hlt
  b_guarded := fun x hm hxb hxa hadj hlt => h.a_guarded x hm hxa hxb hadj hlt
  uA_tri := h.uB_tri
  uB_tri := h.uA_tri

end Definitions

section BipartiteAgreement

open Roommates.Convergence.FragmentGen

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- On any 2-colored graph, non-trivial strict roommates fragments coincide with
`FragmentGen.HasNontrivialStrictFragment`. -/
theorem hasNontrivialStrictRoommatesFragment_iff_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasNontrivialStrictFragment G c p := by
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    refine ⟨S ∩ firms c, S ∩ workers c, ⟨μ, ?_⟩, ?_⟩
    · have hmap : ∀ x ∈ S, (x ∈ firms c → μ.val x ∈ workers c) ∧
          (x ∈ workers c → μ.val x ∈ firms c) := by
        intro x hx
        have hadj := (hS.stable.1 x).resolve_left (hS.maps_closed x hx).1
        have hne := hc x (μ.val x) hadj
        constructor
        · intro hf; exact mem_workers.mpr (by have := mem_firms.mp hf; cases h : c (μ.val x) <;> simp_all)
        · intro hw; exact mem_firms.mpr (by have := mem_workers.mp hw; cases h : c (μ.val x) <;> simp_all)
      refine ⟨hS.stable, Finset.inter_subset_right, Finset.inter_subset_right, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hS.nonempty
        cases hcx : c x
        · exact ⟨μ.val x, Finset.mem_inter.mpr ⟨(hS.maps_closed x hx).2, (hmap x hx).2 (mem_workers.mpr hcx)⟩⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨hx, mem_firms.mpr hcx⟩⟩
      · obtain ⟨y, hmy, hyS⟩ := hS.proper_matched
        cases hcy : c y
        · have hadj := (hS.stable.1 y).resolve_left hmy
          have hcf : μ.val y ∈ firms c :=
            mem_firms.mpr (by have := hc y (μ.val y) hadj; cases h : c (μ.val y) <;> simp_all)
          refine ⟨μ.val y, hcf, fun h => hmy (by rw [← h, μ.2 y]), fun h => hyS ?_⟩
          simpa [μ.2 y] using (hS.maps_closed _ (Finset.mem_inter.mp h).1).2
        · exact ⟨y, mem_firms.mpr hcy, hmy, fun h => hyS (Finset.mem_inter.mp h).1⟩
      · intro f hf
        have hf' := Finset.mem_inter.mp hf
        exact Finset.mem_inter.mpr ⟨(hS.maps_closed f hf'.1).2, (hmap f hf'.1).1 hf'.2⟩
      · intro w hw
        have hw' := Finset.mem_inter.mp hw
        exact Finset.mem_inter.mpr ⟨(hS.maps_closed w hw'.1).2, (hmap w hw'.1).2 hw'.2⟩
      · intro f hf w hw hadj hw_not
        exact hS.dom f (Finset.mem_inter.mp hf).1 w hadj (fun h => hw_not (Finset.mem_inter.mpr ⟨h, hw⟩))
      · intro w hw f hf hadj hf_not
        exact hS.dom w (Finset.mem_inter.mp hw).1 f hadj (fun h => hf_not (Finset.mem_inter.mpr ⟨h, hf⟩))
    · intro htriv
      apply hnt; intro μ₁ μ₂ h1 h2 x hx
      have hagree := htriv μ₁ μ₂ h1 h2
      cases hcx : c x
      · exact hagree.2 x (Finset.mem_inter.mpr ⟨hx, mem_workers.mpr hcx⟩)
      · exact hagree.1 x (Finset.mem_inter.mpr ⟨hx, mem_firms.mpr hcx⟩)
  · rintro ⟨F', W', ⟨μ, hS⟩, hnt⟩
    refine ⟨F' ∪ W', ⟨μ, ?_⟩, ?_⟩
    · refine ⟨hS.stable, ?_, ?_, ?_, ?_⟩
      · obtain ⟨f, hf⟩ := hS.nonempty; exact ⟨f, Finset.mem_union_left _ hf⟩
      · obtain ⟨f, hcf, hmf, hf_not⟩ := hS.proper_matched
        refine ⟨f, hmf, fun h => ?_⟩
        rcases Finset.mem_union.mp h with hfF | hfW
        · exact hf_not hfF
        · have := mem_firms.mp hcf; have := mem_workers.mp (hS.sub_workers hfW); simp_all
      · intro x hx
        rcases Finset.mem_union.mp hx with hf | hw
        · have hmw := hS.maps_firms x hf
          have hcf := mem_firms.mp (hS.sub_firms hf)
          have hcw := mem_workers.mp (hS.sub_workers hmw)
          exact ⟨fun heq => by rw [heq] at hcw; simp_all, Finset.mem_union_right _ hmw⟩
        · have hmf := hS.maps_workers x hw
          have hcw := mem_workers.mp (hS.sub_workers hw)
          have hcf := mem_firms.mp (hS.sub_firms hmf)
          exact ⟨fun heq => by rw [heq] at hcf; simp_all, Finset.mem_union_left _ hmf⟩
      · intro x hx y hadj hy_not
        rcases Finset.mem_union.mp hx with hf | hw
        · have hcf := mem_firms.mp (hS.sub_firms hf)
          have hcw : y ∈ workers c :=
            mem_workers.mpr (by have := hc x y hadj; cases h : c y <;> simp_all)
          exact hS.firm_dom x hf y hcw hadj (fun h => hy_not (Finset.mem_union_right _ h))
        · have hcw := mem_workers.mp (hS.sub_workers hw)
          have hcf : y ∈ firms c :=
            mem_firms.mpr (by have := hc x y hadj; cases h : c y <;> simp_all)
          exact hS.worker_dom x hw y hcf hadj (fun h => hy_not (Finset.mem_union_left _ h))
    · intro htriv
      apply hnt; intro μ₁ μ₂ h1 h2
      exact ⟨fun f hf => htriv μ₁ μ₂ h1 h2 f (Finset.mem_union_left _ hf),
        fun w hw => htriv μ₁ μ₂ h1 h2 w (Finset.mem_union_right _ hw)⟩


omit [DecidableEq α] in
private theorem guarded_to_bipartite_aux
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {μ μ₂ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hca : a ∈ firms c) (h2 : IsKStable G p.rank 1 μ₂)
    {x : α} (hmx : μ.val x ≠ x) (hxa : x ≠ a) (hxb : x ≠ b) (hdiff : μ₂.val x ≠ μ.val x) :
    HasNontrivialGuardedFragment G c p := by
  have hadj_ab : G.Adj a b := by
    have := (hG.stable.1 a).resolve_left (by rw [hG.matched]; exact hG.ne_pair.symm)
    rwa [hG.matched] at this
  have hcb : b ∈ workers c :=
    mem_workers.mpr (by have := hc a b hadj_ab; have := mem_firms.mp hca; cases h : c b <;> simp_all)
  have hf_diff : ∃ f ∈ firms c, μ.val f ≠ f ∧ f ≠ a ∧ μ₂.val f ≠ μ.val f := by
    cases hcx : c x
    · have hadj_x := (hG.stable.1 x).resolve_left hmx
      have hcf : μ.val x ∈ firms c :=
        mem_firms.mpr (by have := hc x (μ.val x) hadj_x; cases h : c (μ.val x) <;> simp_all)
      refine ⟨μ.val x, hcf, fun h => hmx (by rw [← h, μ.2 x]),
        fun h => hxb (by rw [← hG.matched, ← h, μ.2 x]), fun h => hdiff ?_⟩
      rw [μ.2 x] at h; exact (calc μ₂.val x = μ₂.val (μ₂.val (μ.val x)) := by rw [h]
        _ = μ.val x := μ₂.2 _)
    · exact ⟨x, mem_firms.mpr hcx, hmx, hxa, hdiff⟩
  obtain ⟨f₀, hcf₀, hmf₀, hfn₀, hdiff₀⟩ := hf_diff
  refine ⟨μ, μ₂, a, b, uB, uA, ?_, h2, f₀, hcf₀, hmf₀, hfn₀, hdiff₀⟩
  refine ⟨hG.stable, hca, hcb, hG.matched, ⟨f₀, hcf₀, hmf₀, hfn₀⟩, ?_, ?_, ?_, ?_⟩
  · rcases hG.uB_guard with rfl | ⟨hfix, hadj⟩
    · exact Or.inl rfl
    · right
      have hcu : uB ∈ firms c :=
        mem_firms.mpr (by have := hc b uB hadj; have := mem_workers.mp hcb; cases h : c uB <;> simp_all)
      exact ⟨hcu, hfix, hadj.symm⟩
  · rcases hG.uA_guard with rfl | ⟨hfix, hadj⟩
    · exact Or.inl rfl
    · right
      have hcu : uA ∈ workers c :=
        mem_workers.mpr (by have := hc a uA hadj; have := mem_firms.mp hca; cases h : c uA <;> simp_all)
      exact ⟨hcu, hfix, hadj⟩
  · intro f hcf hmf hfa hadj hlt
    have hfb : f ≠ b := fun heq => by
      have := mem_firms.mp hcf; have := mem_workers.mp hcb; rw [heq] at *; simp_all
    exact hG.b_guarded f hmf hfa hfb hadj hlt
  · intro w hcw hmw hwb hadj hlt
    have hwa : w ≠ a := fun heq => by
      have := mem_workers.mp hcw; have := mem_firms.mp hca; rw [heq] at *; simp_all
    exact hG.a_guarded w hmw hwa hwb hadj.symm hlt

omit [DecidableEq α] in
/-- On any 2-colored graph, non-trivial guarded roommates fragments coincide with
`FragmentGen.HasNontrivialGuardedFragment`. -/
theorem hasNontrivialGuardedRoommatesFragment_iff_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialGuardedRoommatesFragment G p ↔ HasNontrivialGuardedFragment G c p := by
  constructor
  · rintro ⟨μ, μ₂, a, b, uA, uB, hG, h2, x, hmx, hxa, hxb, hdiff⟩
    cases hca : c a
    · have hadj_ab : G.Adj a b := by
        have := (hG.stable.1 a).resolve_left (by rw [hG.matched]; exact hG.ne_pair.symm)
        rwa [hG.matched] at this
      have hcb : b ∈ firms c :=
        mem_firms.mpr (by have := hc a b hadj_ab; cases h : c b <;> simp_all)
      exact guarded_to_bipartite_aux hc hG.symm hcb h2 hmx hxb hxa hdiff
    · exact guarded_to_bipartite_aux hc hG (mem_firms.mpr hca) h2 hmx hxa hxb hdiff
  · rintro ⟨μ, μ₂, fStar, wStar, uF, uW, hG, h2, f₀, hcf₀, hmf₀, hfn₀, hdiff₀⟩
    have hcfS := mem_firms.mp hG.fStar_firm
    have hcwS := mem_workers.mp hG.wStar_worker
    have hfw : fStar ≠ wStar := fun h => by rw [h] at hcfS; simp_all
    have hf₀_ne_w : f₀ ≠ wStar := fun h => by
      have := mem_firms.mp hcf₀; rw [h] at this; simp_all
    refine ⟨μ, μ₂, fStar, wStar, uW, uF, ?_, h2, f₀, hmf₀, hfn₀, hf₀_ne_w, hdiff₀⟩
    refine ⟨hG.stable, hfw, hG.matched, ⟨f₀, hmf₀, hfn₀, hf₀_ne_w⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hG.uW_guard with h | ⟨_, hfix, hadj⟩
      · exact Or.inl h
      · exact Or.inr ⟨hfix, hadj⟩
    · rcases hG.uF_guard with h | ⟨_, hfix, hadj⟩
      · exact Or.inl h
      · exact Or.inr ⟨hfix, hadj.symm⟩
    · intro hW hF heq
      rcases hG.uW_guard with h | ⟨hcW, _, _⟩
      · exact hW h
      · rcases hG.uF_guard with h | ⟨hcF, _, _⟩
        · exact hF h
        · have := mem_workers.mp hcW; have := mem_firms.mp hcF; rw [heq] at *; simp_all
    · intro x hmx hxf hxw hadj hlt
      have hcx : x ∈ workers c :=
        mem_workers.mpr (by have := hc x fStar hadj; cases h : c x <;> simp_all)
      exact hG.worker_guarded x hcx hmx hxw hadj.symm hlt
    · intro x hmx hxf hxw hadj hlt
      have hcx : x ∈ firms c :=
        mem_firms.mpr (by have := hc x wStar hadj; cases h : c x <;> simp_all)
      exact hG.firm_guarded x hcx hmx hxf hadj hlt
    · intro hW hadj _
      rcases hG.uW_guard with h | ⟨hcW, _, _⟩
      · exact False.elim (hW h)
      · have := hc uW wStar hadj; have := mem_workers.mp hcW; simp_all
    · intro hF hadj _
      rcases hG.uF_guard with h | ⟨hcF, _, _⟩
      · exact False.elim (hF h)
      · have := hc uF fStar hadj; have := mem_firms.mp hcF; simp_all

/-- On any 2-colored graph, `HasRoommatesFragment` coincides with
`FragmentGen.HasGeneralizedFragment`. -/
theorem hasRoommatesFragment_iff_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasRoommatesFragment G p ↔ HasGeneralizedFragment G c p :=
  or_congr (hasNontrivialStrictRoommatesFragment_iff_bipartite hc p)
    (hasNontrivialGuardedRoommatesFragment_iff_bipartite hc p)

end BipartiteAgreement
end Roommates.Convergence.RoommatesAny
