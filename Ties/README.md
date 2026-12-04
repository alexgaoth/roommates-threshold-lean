# Ties: `k`-stable matchings when preference lists have ties

Added on 2026-12-01. One Lean file, `Ties/Main.lean` (21,346 lines, 191 public theorems). It
imports Part 2 (`RoommatesGraph`). Versions: the first had 107 theorems, the second 124, the
third 142 (all on 2026-12-01), the fourth 158 (2026-12-02), the fifth 191 (2026-12-04). No
statement of an earlier version changed (the fifth, sixth and seventh audits compared the
elaborated types of the earlier theorems).

## The question

The last section of Fanelli and Moscardelli (*Approximately Stable Matching*, ECAI 2025,
[doi:10.3233/FAIA251234](https://doi.org/10.3233/FAIA251234)) names preference lists with ties
as a direction for further study. `k`-stability counts rank positions, and the paper does not
say which rank a tied partner has.

**The model here is ours.** A `TieProfile` gives each agent a weak order of its neighbours. We
study four rank conventions. For an agent with one first choice, two tied second choices and
one last choice, the ranks are:

| Convention | Ranks | Rank of a single agent |
|---|---|---|
| `dense` | 1, 2, 2, 3 | number of tie classes + 1 |
| `comp` (competition rank) | 1, 2, 2, 4 | degree + 1 |
| `maxRank` | 1, 3, 3, 4 | degree + 1 |
| `midRank` | 1, 2.5, 2.5, 4 | degree + 1 |

Lean has `midRank` with doubled ranks and the gap `2k`. A pair `k`-blocks a matching when both
agents gain at least `k` rank positions. In the strong version one agent gains at least `k`
and the other is not worse off. For `k = 1` they agree with weak stability and strong
stability, which the file restates as `IsWeaklyStable` and `IsStronglyStable`
(`isKStable_one_iff_isWeaklyStable`, `isStrongKStable_one_iff_isStronglyStable`).

The results below show that the answers depend on the convention. That is the main limit of
this folder, and also its main message.

## Statements (Lean, `namespace Roommates.Ties`)

**Bounded degree: ties change nothing.** The threshold of Part 2 holds for each convention.

```lean
theorem tiesDegreeThreshold_eq (c : TieConvention) (Δ : ℕ) :
    tiesDegreeThreshold c Δ = (Δ + 2) / 2
```

**The `dense` convention: ties change nothing on any graph.**

```lean
theorem tiesGraphThreshold_dense_eq (G : SimpleGraph α) [DecidableRel G.Adj] :
    tiesGraphThreshold .dense G = graphThreshold G
```

**Complete graphs: the other three conventions add one.** The strict value is `(N - 1) / 2` for
`N ≥ 7` (Part 1).

```lean
theorem tiesCompleteThreshold_comp {N : ℕ} (hN : 1 ≤ N) :
    tiesCompleteThreshold .comp N = (N + 1) / 2
-- the same statement: tiesCompleteThreshold_maxRank, tiesCompleteThreshold_midRank
theorem tiesCompleteThreshold_dense_of_ge_seven {N : ℕ} (hN : 7 ≤ N) :
    tiesCompleteThreshold .dense N = (N - 1) / 2
```

**Graphs that are not complete.**

```lean
-- A 2r-regular graph with a triangle whose removal leaves a perfect matching.
theorem tiesGraphThreshold_triangle_factor {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hreg : ∀ v : α, G.degree v = 2 * r)
    {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (M : Matching α)
    (hM : ∀ x : α, x ∉ ({a, b, c} : Finset α) →
      G.Adj x (M.val x) ∧ M.val x ∉ ({a, b, c} : Finset α))
    {conv : TieConvention} (hconv : conv = .maxRank ∨ conv = .midRank) :
    tiesGraphThreshold conv G = r + 1

-- Complete tripartite graphs K_{r,r,r}: odd r reaches the degree bound, even r does not.
theorem tiesGraphThreshold_tripartite_eq_degree {r : ℕ} (hodd : Odd r)
    {c : TieConvention} (hc : c ≠ .dense) :
    tiesGraphThreshold c (completeTripartite r) = tiesDegreeThreshold c (2 * r)
theorem tiesGraphThreshold_tripartite_even (c : TieConvention) {t : ℕ} (ht : 2 ≤ t) (heven : 2 ∣ t) :
    tiesGraphThreshold c (completeTripartite t) = t

-- Bipartite graphs, and graphs whose vertices of high degree are pairwise not adjacent.
theorem tiesGraphThreshold_eq_one_of_bipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention)
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    tiesGraphThreshold c G = 1
theorem tiesGraphThreshold_le_of_highDeg_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (hind : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → False) :
    tiesGraphThreshold c G ≤ k

-- Second version. The vertices of degree at least 2k span a bipartite graph, and the
-- vertices of one side have degree at most 2k. This is Theorem 27 of Part 2 for each convention.
theorem tiesGraphThreshold_le_of_highDeg_bipartite_asym {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v)
    (hcap : ∀ v, 2 * k ≤ G.degree v → col v = false → G.degree v ≤ 2 * k) :
    tiesGraphThreshold c G ≤ k
-- also: tiesGraphThreshold_le_of_maxDeg_bipartite,
--       tiesGraphThreshold_completeMultipartite_le_of_two_large_parts
```

**`maxRank` can raise the threshold by any amount.** `sunClique r` is a clique with pendant
vertices. The cause is the convention: a block of tied partners at the end of a list all get
the last rank.

```lean
theorem tiesGraphThreshold_sunClique_maxRank_eq (r : ℕ) :
    tiesGraphThreshold .maxRank (sunClique r) = 2 * r + 2
theorem graphThreshold_sunClique_le (r : ℕ) :
    graphThreshold (sunClique r) ≤ r + 2
```

**`comp` can be above `midRank` and above `maxRank`, and 2 above strict lists (second
version).** `compSepGraph k` is a triangle; each of its 3 vertices has `2k - 2` private copies
of the complete bipartite graph `K_{k,k}`, each joined to it by one edge. It has
`3 + 12k(k - 1)` vertices: 27 for `k = 2`, 507 for `k = 7`. The cause is again the convention:
with `comp`, a block of `k` tied first choices all get rank 1, and the next partner gets rank
`k + 1`.

```lean
theorem tiesGraphThreshold_compSepGraph_comp {k : ℕ} (hk : 2 ≤ k) :
    tiesGraphThreshold .comp (compSepGraph k) = k + 1
theorem tiesGraphThreshold_compSepGraph_le_of_ne_comp {k : ℕ} (hk : 2 ≤ k) (c : TieConvention)
    (hc : c ≠ .comp) : tiesGraphThreshold c (compSepGraph k) ≤ k
-- strict lists: one less again, for k ≥ 7
theorem graphThreshold_compSepGraph_le_of_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) ≤ k - 1
theorem tiesGraphThreshold_compSepGraph_gap_ge_two {k : ℕ} (hk : 7 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k)
```

So the conventions have no fixed order: `maxRank` is above `comp` on `sunClique r`, and `comp`
is above `maxRank` and `midRank` on `compSepGraph k`.

The fourth version has the same bound from `k = 5` (243 vertices):

```lean
theorem tiesGraphThreshold_compSepGraph_gap_ge_two_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k)
```

Computed by the audits, not Lean and with no certificate: `5` is the least such `k` on this
family (for `k = 2, 3, 4` a strict profile on the full graph has no `(k - 1)`-stable
matching). On each connected graph with at most 8 vertices, `comp` is at most `midRank`, at
most `maxRank`, and at most 1 above strict lists.

**`midRank` can be above `maxRank` (third version).** `midMaxSepGraph k` is a triangle with
`2k - 2` copies of a bipartite gadget on each of its 3 vertices (`3 + 3(2k - 2)(4k - 2)`
vertices: 123 for `k = 3`).

```lean
theorem tiesGraphThreshold_midMaxSepGraph_midRank {k : ℕ} (hk : 3 ≤ k) :
    tiesGraphThreshold .midRank (midMaxSepGraph k) = k + 1
theorem tieGraphBound_midMaxSepGraph_maxRank {k : ℕ} (hk : 3 ≤ k) :
    TieGraphBound .maxRank (midMaxSepGraph k) k
theorem exists_tiesGraphThreshold_midRank_gt_maxRank :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 123 ∧
      tiesGraphThreshold .maxRank G < tiesGraphThreshold .midRank G
```

**No bound on the distance from strict lists, for `comp` and for `midRank` (third version).**
For `maxRank` this is the `sunClique` result above.

```lean
theorem tiesGraphThreshold_compSepGraph_gap_unbounded {k g : ℕ}
    (hg : 1 ≤ g) (hk : 6 * g * g + 10 * g + 3 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + (g + 1) ≤
    tiesGraphThreshold .comp (compSepGraph k)
theorem forall_exists_tiesGraphThreshold_comp_gap (G_gap : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Roommates.graphThreshold G + G_gap ≤ tiesGraphThreshold .comp G
theorem forall_exists_tiesGraphThreshold_midRank_gap (d : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Roommates.graphThreshold G + d ≤ tiesGraphThreshold .midRank G
-- maxRank against midRank, on sunClique:
theorem sunClique_maxRank_midRank_gap (M : ℕ) :
    tiesGraphThreshold .midRank (sunClique (2 * M + 2)) + (M + 1) ≤
    tiesGraphThreshold .maxRank (sunClique (2 * M + 2))
```

**The cap in the bipartite bound is needed for `comp` (third version).** In
`tiesGraphThreshold_le_of_highDeg_bipartite_asym` the vertices of one side have degree at most
`2k`. Without this cap the bound fails for `comp`:

```lean
theorem exists_high_bipartite_not_tieGraphBound_comp :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 45 ∧
      (∃ color : α → Bool, ∀ u v, 4 ≤ G.degree u → 4 ≤ G.degree v → G.Adj u v → color u ≠ color v) ∧
      ¬ TieGraphBound .comp G 2
```

**`midRank` can be above `comp`; and neither difference is bounded (fourth version).**

```lean
-- a graph with 7 vertices and 12 edges
theorem exists_tiesGraphThreshold_midRank_gt_comp :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .comp G < tiesGraphThreshold .midRank G
theorem forall_exists_tiesGraphThreshold_comp_midRank_gap (M : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .midRank G + M ≤ tiesGraphThreshold .comp G
theorem forall_exists_tiesGraphThreshold_midRank_comp_gap (M : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .comp G + M ≤ tiesGraphThreshold .midRank G
```

**Exact `maxRank` thresholds on two families, a 15-vertex graph, and "5 is sharp" (fifth
version).** A lower bound for `maxRank` from an odd cycle of high-degree vertices
(`not_tieGraphBound_maxRank_of_partial_forced_odd_cycle`) gives the exact `maxRank` threshold of
two families of the earlier versions. So the two differences that are open in the table below
are exactly 1 on these families.

```lean
theorem tiesGraphThreshold_maxRank_compSepGraph {k : ℕ} (hk : 2 ≤ k) :
    tiesGraphThreshold .maxRank (compSepGraph k) = k
theorem tiesGraphThreshold_compSepGraph_comp_eq_maxRank_add_one {k : ℕ} (hk : 2 ≤ k) :
    tiesGraphThreshold .comp (compSepGraph k) =
      tiesGraphThreshold .maxRank (compSepGraph k) + 1
theorem tiesGraphThreshold_midMaxSepGraph_midRank_eq_maxRank_add_one {k : ℕ} (hk : 3 ≤ k) :
    tiesGraphThreshold .midRank (midMaxSepGraph k) =
      tiesGraphThreshold .maxRank (midMaxSepGraph k) + 1
```

`smallCompSep15Graph` (a triangle with three copies of `K_{2,2}`, 15 vertices) has the exact
thresholds `dense` 2, `midRank` 2, `comp` 3, `maxRank` 3
(`tiesGraphThreshold_smallCompSep15Graph_dense`, `…_midRank`, `…_comp`, `…_maxRank`): `comp` is
above `midRank` on 15 vertices. It is not the smallest such graph: the seventh audit computed
a graph with 10 vertices where `comp` is 3 and the other values are 2 (not in Lean).

The corollary of the fourth version "for `5 ≤ k` the `comp` threshold of `compSepGraph k` is
at least 2 above strict lists" cannot have `4 ≤ k`:

```lean
theorem graphThreshold_compSepGraph_four : Roommates.graphThreshold (compSepGraph 4) = 4
theorem tiesGraphThreshold_compSepGraph_four_gap_eq_one :
    tiesGraphThreshold .comp (compSepGraph 4) = Roommates.graphThreshold (compSepGraph 4) + 1
```

**The order of the conventions: what Lean has.** Each cell answers "is the threshold of the
row at most the threshold of the column on each graph?". `strict` and `dense` are equal
(`tiesGraphThreshold_dense_eq`) and at most each other convention
(`graphThreshold_le_tiesGraphThreshold`).

| row \ column | `strict` = `dense` | `comp` | `midRank` | `maxRank` |
|---|---|---|---|---|
| `comp` | no, and no bound on the difference | | no, and no bound on the difference | no (27 vertices) |
| `midRank` | no, and no bound on the difference | no, and no bound on the difference | | no (123 vertices) |
| `maxRank` | no, and no bound on the difference | no, and no bound on the difference | no, and no bound on the difference | |

Each "no" is a Lean counterexample, so no convention other than `dense` is below another one
on each graph. Open: is the difference `comp - maxRank` bounded, and is `midRank - maxRank`
bounded? In Lean the difference is exactly 1 on the two families above (fifth version).
Computed, not Lean: on each connected graph with at most 6 vertices `comp ≤ maxRank` and
`midRank ≤ maxRank` (143 graphs, exact; the seventh audit reproduced it), and the same on
the 853 connected graphs with 7 vertices (the project's census; the audit reproduced a sample
of 250). Five maps of profiles that could give a proof of "at most 1" fail on `K_6` and
`K_7`. No graph with a difference of 2 is known.

From the fifth audit, not Lean:
- Computed (a formula over all matchings, no certificate): a graph with 49 vertices and a
  strict profile with no 2-stable matching, where the vertices of degree at least 4 span a
  bipartite graph. So the cap is needed for strict lists too, and then for each convention.
- An argument of the audit that nobody checked: the hypothesis `6g² + 10g + 3 ≤ k` is far
  from sharp (the audit's counting argument gives the bound with `g = 2` from `k = 14`; the
  theorem gives it from `k = 47`).

**Strong `k`-stability: exact thresholds.**

```lean
theorem strongDegreeThreshold_comp (Δ : ℕ) :
    strongDegreeThreshold .comp Δ = if Δ ≤ 1 then 1 else Δ + 1
theorem strongDegreeThreshold_dense (Δ : ℕ) :
    strongDegreeThreshold .dense Δ =
      if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1
-- also: strongDegreeThreshold_maxRank, strongDegreeThreshold_midRank
theorem strongCompleteThreshold_dense {N : ℕ} (hN : 1 ≤ N) :
    strongCompleteThreshold .dense N =
      if N ≤ 2 then 1 else if N = 4 then 3 else if Odd N then N - 1 else N - 2
-- also: strongCompleteThreshold_midRank; comp and maxRank by cases
```

**Strong `k`-stability: the order of the conventions (fifth version).** For each graph:

```lean
theorem strongGraphThreshold_comp_le_maxRank_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongGraphThreshold .comp G ≤ strongGraphThreshold .maxRank G + 1
theorem strongGraphThreshold_midRank_le_maxRank_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongGraphThreshold .midRank G ≤ strongGraphThreshold .maxRank G + 1
theorem strongGraphThreshold_comp_le_two_mul_midRank {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongGraphThreshold .comp G ≤ 2 * strongGraphThreshold .midRank G
theorem strongStrictGraphThreshold_le_strongGraphThreshold {α : Type*} [Fintype α] [DecidableEq α]
    (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongStrictGraphThreshold G ≤ strongGraphThreshold c G
```

`strongStrictGraphThreshold` is the strong threshold for strict lists (a new definition of
this version). Some differences are not bounded: on `K_{r+1,r}` each convention is at least
`r` above strict lists (`strongGraphThreshold_strict_gap_unbounded`), and on `K_{2,r}` five
differences grow with `r` (`strongGraphThreshold_k2r_unbounded_gaps`). So in the strong
version `comp - maxRank` and `midRank - maxRank` are at most 1 on each graph; in the version
of the table above these are the two open cells. Open in the strong version: is
`midRank ≤ maxRank` on each graph; are `comp - dense` and `comp - midRank` bounded.

**A reduction from weak stability to `k`-stability, for each `k ≥ 2` and each convention.**

```lean
theorem padReduceProfile_exists_isKStable_iff {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {k : ℕ} (hk : 2 ≤ k)
    (c : TieConvention) :
    (∃ μ : Matching α, p.IsWeaklyStable μ) ↔
      (∃ μ' : Matching (α ⊕ PadVertex α k), (padReduceProfile p k).IsKStable c k μ')
```

The new instance has `|α| · (4k - 1)` vertices and is complete when `G` is complete. With the
theorem of Ronn (1990) that a weakly stable matching is NP-complete to decide for roommates
with ties, this gives NP-completeness with ties for each fixed `k ≥ 2`. The theorem of Ronn,
the polynomial running time of the map and membership in NP are not formalized here.

## Check it

```bash
lake exe cache get
lake build Ties
lake env lean Ties/Audit.lean
```

`Ties/Audit.lean` prints the axioms of each of the 191 public theorems. Each one shows only
`propext`, `Classical.choice`, `Quot.sound`. The CI runs the same commands.

## Limits

- The four conventions are our model, not the model of a paper. A result for one convention
  says nothing about another one: `dense` never changes a threshold, `maxRank` can change it
  by any amount, and the conventions have no fixed order.
- No person has refereed the proofs, and no person of the field has read this folder. The
  Lean kernel checks the statements above; it does not check this README.
- No earlier result found for thresholds of `k`-stability with ties. The search was automatic
  and is not proof that no earlier result exists. If you know earlier work, please open an
  issue.
- The proofs were written by AI agents (Factory Droid) and audited eight times by separate AI
  sessions with their own programs. `Main.lean` is the file of the eighth audit; the seventh
  and the eighth audit judged the two halves of the fifth version (16 and 17 theorems). The
  fourth to eighth audits had 5, 4, 4, 6 and 4 findings, all in the documents and test
  programs of the project, none in a Lean statement. The seventh audit found that 9 of 14
  computed claims of the project's notes on the two open cells have no saved program: this
  README gives only the computed claims that the audit reproduced. The project's proofs in words are not in this
  repository, and the audits found errors in them: the Lean file is the proof.
- SHA-256 of `Main.lean`: fifth version (eighth audit)
  `8ab2816a0390d092f1c531827562395cbee6aa9415dffc54db1ab26b197d8e3b`; fourth version (sixth audit)
  `4c769af162be6aaf67fae145013e99aa35db1d46c162fb1e23a662c907950eac`; third version (fifth
  audit) `747579e858eeb557d9a0da77dabe9b60cd0451a8e94641daa637e592e47f8975`; second version (fourth
  audit) `feab8caf5bfd80ac02541a0e0b40c11f104e6930078158324af72938403468bf`; first version
  (third audit) `5baa012b30cffb7904a5edb09d7968dff930c9ad7eb69b5ac34b043fcee516ef`.
