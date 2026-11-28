import RoommatesEven.Sec4

/-!
# Components of `G` in the residual case
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

section CompHelpers

variable {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}

/-- The matching `ν` with the edge `a b` added: `a ↔ b`; the old partners of `a` and `b` become
fixed points; the other agents do not change. -/
private def addE (ν : Fin (2 * m + 2) → Fin (2 * m + 2)) (a b : Fin (2 * m + 2)) :
    Fin (2 * m + 2) → Fin (2 * m + 2) :=
  fun i => if i = a then b else if i = b then a else if i = ν a then i
    else if i = ν b then i else ν i

private theorem addE_left (ν : Fin (2 * m + 2) → Fin (2 * m + 2)) (a b : Fin (2 * m + 2)) :
    addE ν a b a = b := by
  simp only [addE, if_true]

private theorem addE_right {a b : Fin (2 * m + 2)} (hab : a ≠ b) : addE ν a b b = a := by
  simp only [addE, if_neg hab.symm, if_true]

private theorem addE_fixl {a b k : Fin (2 * m + 2)} (hk : k = ν a) (h1 : k ≠ a) (h2 : k ≠ b) :
    addE ν a b k = k := by
  simp only [addE, if_neg h1, if_neg h2, if_pos hk]

private theorem addE_fixr {a b k : Fin (2 * m + 2)} (hk : k = ν b) (h1 : k ≠ a) (h2 : k ≠ b) :
    addE ν a b k = k := by
  simp only [addE, if_neg h1, if_neg h2, if_pos hk, ite_self]

private theorem addE_other {a b k : Fin (2 * m + 2)} (h1 : k ≠ a) (h2 : k ≠ b) (h3 : k ≠ ν a)
    (h4 : k ≠ ν b) : addE ν a b k = ν k := by
  simp only [addE, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- A fixed point of `addE ν a b` is an old partner of `a` or `b`, or a fixed point of `ν`. -/
private theorem addE_fix {a b k : Fin (2 * m + 2)} (hab : a ≠ b) (hk : addE ν a b k = k) :
    k ≠ a ∧ k ≠ b ∧ (k = ν a ∨ k = ν b ∨ ν k = k) := by
  by_cases h1 : k = a
  · rw [h1, addE_left] at hk
    exact absurd hk.symm hab
  · by_cases h2 : k = b
    · rw [h2, addE_right hab] at hk
      exact absurd hk hab
    · refine ⟨h1, h2, ?_⟩
      by_cases h3 : k = ν a
      · exact Or.inl h3
      · by_cases h4 : k = ν b
        · exact Or.inr (Or.inl h4)
        · rw [addE_other h1 h2 h3 h4] at hk
          exact Or.inr (Or.inr hk)

private theorem addE_GM {a b : Fin (2 * m + 2)} (hν : GM p ν) (hab : adj p a b) :
    GM p (addE ν a b) := by
  have hne := adj_ne hab
  have hinv := hν.1
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases h1 : i = a
    · rw [h1, addE_left, addE_right hne]
    · by_cases h2 : i = b
      · rw [h2, addE_right hne, addE_left]
      · by_cases h3 : i = ν a
        · rw [addE_fixl h3 h1 h2, addE_fixl h3 h1 h2]
        · by_cases h4 : i = ν b
          · rw [addE_fixr h4 h1 h2, addE_fixr h4 h1 h2]
          · rw [addE_other h1 h2 h3 h4]
            have e1 : ν i ≠ a := fun e => h3 (by rw [← e, hinv])
            have e2 : ν i ≠ b := fun e => h4 (by rw [← e, hinv])
            have e3 : ν i ≠ ν a := fun e => h1 (by
              have := congrArg ν e
              rwa [hinv, hinv] at this)
            have e4 : ν i ≠ ν b := fun e => h2 (by
              have := congrArg ν e
              rwa [hinv, hinv] at this)
            rw [addE_other e1 e2 e3 e4, hinv]
  · by_cases h1 : i = a
    · right
      rw [h1, addE_left]
      exact hab
    · by_cases h2 : i = b
      · right
        rw [h2, addE_right hne]
        exact adj_symm hab
      · by_cases h3 : i = ν a
        · left
          exact addE_fixl h3 h1 h2
        · by_cases h4 : i = ν b
          · left
            exact addE_fixr h4 h1 h2
          · rw [addE_other h1 h2 h3 h4]
            exact hν.2 i

/-- A maximal matching of `G` covers exactly the agents that are not isolated. -/
private theorem fix_iso (h : Residual p v I') (hν : Maximal p ν) (k : Fin (2 * m + 2)) :
    ν k = k ↔ Iso p k :=
  (h.rm ν hν k).trans (h.iso k)

/-- **Tool T.** No matching of `G` has a fixed point `a` that is not isolated such that all its
fixed points are `a`, a non-neighbour `b` of `a`, or isolated agents. -/
private theorem toolT (h : Residual p v I') {ν' : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hg : GM p ν') {a b : Fin (2 * m + 2)} (ha : ν' a = a) (hna : ¬ Iso p a)
    (hab : ¬ adj p a b) (hfix : ∀ k, ν' k = k → k = a ∨ k = b ∨ Iso p k) : False := by
  have hmax : Maximal p ν' := by
    refine ⟨hg, fun i j hi hj hij => ?_⟩
    have hi' : ¬ Iso p i := fun hI => hI j hij
    have hj' : ¬ Iso p j := fun hI => hI i (adj_symm hij)
    have hne := adj_ne hij
    rcases hfix i hi with e | e | hI
    · rcases hfix j hj with e' | e' | hI
      · exact hne (e.trans e'.symm)
      · rw [e, e'] at hij
        exact hab hij
      · exact hj' hI
    · rcases hfix j hj with e' | e' | hI
      · rw [e, e'] at hij
        exact hab (adj_symm hij)
      · exact hne (e.trans e'.symm)
      · exact hj' hI
    · exact hi' hI
  exact hna ((h.iso a).1 ((h.rm ν' hmax a).1 ha))

/-- **Lemma L1.** `{y, ν y}` and `{a, ν a}` are two different edges of the matching. If an edge
of `G` joins them, then `y` has a neighbour in `{a, ν a}`. -/
private theorem L1 (h : Residual p v I') (hν : Maximal p ν) {y a : Fin (2 * m + 2)}
    (hy : ν y ≠ y) (h1 : a ≠ y) (h2 : a ≠ ν y)
    (he : adj p y a ∨ adj p y (ν a) ∨ adj p (ν y) a ∨ adj p (ν y) (ν a)) :
    adj p y a ∨ adj p y (ν a) := by
  have hinv := hν.1.1
  have hfi := fix_iso h hν
  have hyI : ¬ Iso p y := fun hI => hy ((hfi y).2 hI)
  have dyb : y ≠ ν a := fun e => h2 (by rw [e, hinv])
  by_contra hc
  push_neg at hc
  obtain ⟨hc1, hc2⟩ := hc
  rcases he with he | he | he | he
  · exact hc1 he
  · exact hc2 he
  · -- the edge `(ν y) a`: the new matching has the fixed points `y` and `ν a`
    refine toolT h (addE_GM hν.1 he) (a := y) (b := ν a)
      (addE_fixl (hinv y).symm hy.symm h1.symm) hyI hc2 (fun k hk => ?_)
    obtain ⟨-, -, k3 | k3 | k3⟩ := addE_fix (adj_ne he) hk
    · exact Or.inl (k3.trans (hinv y))
    · exact Or.inr (Or.inl k3)
    · exact Or.inr (Or.inr ((hfi k).1 k3))
  · -- the edge `(ν y) (ν a)`: the new matching has the fixed points `y` and `a`
    refine toolT h (addE_GM hν.1 he) (a := y) (b := a)
      (addE_fixl (hinv y).symm hy.symm dyb) hyI hc1 (fun k hk => ?_)
    obtain ⟨-, -, k3 | k3 | k3⟩ := addE_fix (adj_ne he) hk
    · exact Or.inl (k3.trans (hinv y))
    · exact Or.inr (Or.inl (k3.trans (hinv a)))
    · exact Or.inr (Or.inr ((hfi k).1 k3))

/-- **Lemma L2.** `{y, ν y}`, `{a, ν a}`, `{c, ν c}` are three different edges of the matching,
with the edges `y a` and `a c` of `G`. Then `y` is a neighbour of `ν c`. -/
private theorem L2 (h : Residual p v I') (hν : Maximal p ν) {y a c : Fin (2 * m + 2)}
    (hya : adj p y a) (hac : adj p a c) (h2 : a ≠ ν y) (h3 : c ≠ y) (h4 : c ≠ ν y)
    (h6 : c ≠ ν a) : adj p y (ν c) := by
  have hg := hν.1
  have hinv := hg.1
  have hfi := fix_iso h hν
  have dya : y ≠ a := adj_ne hya
  have dac : a ≠ c := adj_ne hac
  have hIy : ¬ Iso p y := fun hI => hI a hya
  have dyu : y ≠ ν y := fun e => hIy ((hfi y).1 e.symm)
  have dab : a ≠ ν a := fun e => (hfi a).1 e.symm c hac
  have hIu : ¬ Iso p (ν y) := fun hI => dyu ((hinv y).symm.trans ((hfi (ν y)).2 hI))
  have dyb : y ≠ ν a := fun e => h2 (by rw [e, hinv])
  have dyd : y ≠ ν c := fun e => h4 (by rw [e, hinv])
  -- Step A: `ν y` and `ν a` are neighbours (the matching `ν` with `y ↔ a`)
  have hub : adj p (ν y) (ν a) := by
    by_contra hn
    refine toolT h (addE_GM hg hya) (a := ν y) (b := ν a)
      (addE_fixl rfl dyu.symm h2.symm) hIu hn (fun k hk => ?_)
    obtain ⟨-, -, k3 | k3 | k3⟩ := addE_fix dya hk
    · exact Or.inl k3
    · exact Or.inr (Or.inl k3)
    · exact Or.inr (Or.inr ((hfi k).1 k3))
  have dub : ν y ≠ ν a := adj_ne hub
  -- Step B: the matching `ν` with `ν y ↔ ν a` and `a ↔ c` has the fixed points `y` and `ν c`
  by_contra hn
  have e1 : addE ν (ν y) (ν a) a = a := addE_fixr (hinv a).symm h2 dab
  have e2 : addE ν (ν y) (ν a) c = ν c :=
    addE_other h4 h6 (by rw [hinv]; exact h3) (by rw [hinv]; exact dac.symm)
  have e3 : addE ν (ν y) (ν a) y = y := addE_fixl (hinv y).symm dyu dyb
  refine toolT h (addE_GM (addE_GM hg hub) hac) (a := y) (b := ν c) ?_ hIy hn (fun k hk => ?_)
  · rw [addE_other dya h3.symm (by rw [e1]; exact dya) (by rw [e2]; exact dyd)]
    exact e3
  · obtain ⟨ka, -, k3 | k3 | k3⟩ := addE_fix dac hk
    · exact absurd (k3.trans e1) ka
    · exact Or.inr (Or.inl (k3.trans e2))
    · obtain ⟨-, -, k4 | k4 | k4⟩ := addE_fix dub k3
      · exact Or.inl (k4.trans (hinv y))
      · exact absurd (k4.trans (hinv a)) ka
      · exact Or.inr (Or.inr ((hfi k).1 k4))

/-- The induction step of the component lemma: one more edge at the far end of the walk. -/
private theorem near_step (h : Residual p v I') (hν : Maximal p ν) {y z z2 : Fin (2 * m + 2)}
    (ih : z = y ∨ adj p y z ∨ adj p y (ν z)) (hz : adj p z z2) :
    z2 = y ∨ adj p y z2 ∨ adj p y (ν z2) := by
  have hg := hν.1
  have hinv := hg.1
  have hfi := fix_iso h hν
  by_cases hzy : z = y
  · rw [hzy] at hz
    exact Or.inr (Or.inl hz)
  have ih' : adj p y z ∨ adj p y (ν z) := ih.resolve_left hzy
  have hIy : ¬ Iso p y := fun hI => ih'.elim (hI _) (hI _)
  have hy : ν y ≠ y := fun e => hIy ((hfi y).1 e)
  have hyu : adj p y (ν y) := (hg.2 y).resolve_left hy
  by_cases hz2y : z2 = y
  · exact Or.inl hz2y
  by_cases hz2u : z2 = ν y
  · rw [hz2u]
    exact Or.inr (Or.inl hyu)
  by_cases hzu : z = ν y
  · -- the edge `(ν y) z2` joins the edges of `y` and `z2`
    rw [hzu] at hz
    exact Or.inr (L1 h hν hy hz2y hz2u (Or.inr (Or.inr (Or.inl hz))))
  by_cases hz2z : z2 = ν z
  · rw [hz2z, hinv]
    exact Or.inr ih'.symm
  -- three different edges of the matching: of `y`, of `z`, of `z2`
  have dz2z : z2 ≠ z := (adj_ne hz).symm
  have d1 : ν z2 ≠ y := fun e => hz2u (by rw [← e, hinv])
  have d2 : ν z2 ≠ ν y := fun e => hz2y (by
    have := congrArg ν e
    rwa [hinv, hinv] at this)
  have key : ∀ a, (a = z ∨ a = ν z) → adj p y a → adj p y z2 ∨ adj p y (ν z2) := by
    intro a haz hya
    have a2 : a ≠ ν y := by
      rcases haz with e | e
      · rw [e]
        exact hzu
      · rw [e]
        intro e'
        have := congrArg ν e'
        rw [hinv, hinv] at this
        exact hzy this
    have a3 : z2 ≠ a := by
      rcases haz with e | e
      · rw [e]
        exact dz2z
      · rw [e]
        exact hz2z
    have a4 : z2 ≠ ν a := by
      rcases haz with e | e
      · rw [e]
        exact hz2z
      · rw [e, hinv]
        exact dz2z
    have d3 : ν z2 ≠ ν a := fun e => a3 (by
      have := congrArg ν e
      rwa [hinv, hinv] at this)
    have hνa : ν a ≠ a := fun e => (hfi a).1 e y (adj_symm hya)
    have hedge : adj p a z2 ∨ adj p a (ν z2) ∨ adj p (ν a) z2 ∨ adj p (ν a) (ν z2) := by
      rcases haz with e | e
      · rw [e]
        exact Or.inl hz
      · rw [e, hinv]
        exact Or.inr (Or.inr (Or.inl hz))
    rcases L1 h hν hνa a3 a4 hedge with hc | hc
    · exact Or.inr (L2 h hν hya hc a2 hz2y hz2u a4)
    · have := L2 h hν hya hc a2 d1 d2 d3
      rw [hinv] at this
      exact Or.inl this
  rcases ih' with h1 | h1
  · exact Or.inr (key z (Or.inl rfl) h1)
  · exact Or.inr (key (ν z) (Or.inr rfl) h1)

end CompHelpers

/-- **Component lemma.** Let `ν` be a maximal matching of `G`. If `z` is in the component of
`y`, then `z = y`, or `z` is a neighbour of `y`, or the partner of `z` is a neighbour of `y`.
(So the component of `y` has at most `2 deg(y)` agents.) -/
theorem near (h : Residual p v I') {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hν : Maximal p ν) {y z : Fin (2 * m + 2)} (hr : (G p).Reachable y z) :
    z = y ∨ adj p y z ∨ adj p y (ν z) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hbc ih => exact near_step h hν ih hbc

end Residual

end Roommates.Even
