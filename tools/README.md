# Programs for the data in GRAPHS.md

These programs are not a part of the Lean proof. They need Python 3, a C compiler (`cc`), and
CaDiCaL (set the environment variable `CADICAL` to the binary, or have `cadical` in `PATH`; a copy
is in the `bin` folder of each Lean 4 toolchain).

**Optional second LRAT checker (`cake_lpr`).** Set the environment variable `CAKE_LPR` to the
path of the formally verified CakeML LRAT checker `cake_lpr`
([github.com/tanyongkiam/cake_lpr](https://github.com/tanyongkiam/cake_lpr), e.g., commit
`033aad5`). When `CAKE_LPR` is set, `certify_all.py`, `certify_sec9_11.py`, `certify_n11.py`,
`certify_n12_reg8.py`, and `smalltight.py` check every LRAT proof with **both** `lrat_check` and
`cake_lpr`. Because `cake_lpr` exits with code `0` even on rejected proofs, every script accepts
a proof only when `cake_lpr` exits `0` **and** prints the exact stdout line `s VERIFIED UNSAT`.

| File | Function |
|---|---|
| `certify_all.py` | One-command end-to-end verifier (10 steps): compiles `check_witness.c` and `lrat_check.c`, verifies all `12,111` census graphs in `data/resultsN.jsonl.gz`, all `11,859` census witnesses + `14` extra witnesses in `data/`, all `550` `n ≤ 7` LRAT proofs (`70` `K = 1` also covered by `Bipartite.lean`, `216` `K = 2` also covered by `TwoHighDeg.lean`, `264` LRAT-only `K = 2`; `444` omitted graphs covered by `Upper.lean`, `VertexCover.lean`, `Card.lean`), all `7,349` `n = 8` embeddings, all `308` non-LEAN edge-maximal `n = 8` LRAT proofs, all `14` Section 9/11 LRAT proofs (calling `certify_sec9_11.py`), the `6k − 9` family (`smalltight.py`: `k = 4..30` trap hypotheses, `k = 4` `check_witness`, `k = 4, 5, 6` LRAT), the `n = 9, k = 3` positive control (`certify_n11.py` on all four 6-regular 9-vertex graphs in both default and `--force-tri3` modes), and step `[10/10]` verifying the `94/94` `8`-regular `12`-vertex data log and `n = 12, k = 4` positive control (`certify_n12_reg8.py --verify-data`). Respects `CAKE_LPR`. Run: `python3 certify_all.py --jobs 4` |
| `certify_sec9_11.py` | Standalone verifier for all `14` Section 9 and Section 11 LRAT proofs (`8` explicit fixed-shape 11-vertex 8-regular probes at `k = 4`, plus `6` complete multipartite upper bounds at `k = 3`: `3` plain CNF and `3` with twin-part automorphism symmetry breaking). Respects `CAKE_LPR`. Run: `python3 certify_sec9_11.py --jobs 4` |
| `certify_n11.py` | Generalized LRAT-certified cube-and-conquer verifier for any `(n, k)` graph with `Δ(G) ≤ 2k` (`--n`, `--k`, `--comp-cycles`, `--h-edges`, `--force-tri3`), plus the batch verifier and independent subdivided-multigraph + Weisfeiler–Lehman enumerator cross-check (`--verify-enum`) for all `251` connected edge-maximal `(n = 11, Δ ≤ 8)` graphs at `k = 4` (soundness proved in `RoommatesGraph/MaxDegBound.lean`). Uses deterministic CaDiCaL conflict limits (`-c`, default `--tri3-conflicts 100000 --u-conflicts 500000`) rather than wall-clock seconds, so cube counts (`9,052 U + 2,049 TRI3 + 7,258 M4 = 18,359` at `n = 11, k = 4`), `split_cubes`, and `lrat_proofs` are fixed across runs. Respects `CAKE_LPR` and records `lrat_proofs`, `split_cubes`, and `cake_lpr_checked` in every output row. Run: `python3 certify_n11.py --verify-enum --jobs 4` |
| `certify_n12_reg8.py` | Self-contained enumerator and LRAT verifier for all `94` `8`-regular `12`-vertex graphs (`85` connected + `9` disconnected cubic complements, OEIS `A002851`) at `k = 4`: splits out the `6` claw-free cubic complements proved in Lean (`EvenDense4.lean`) and certifies all `88` remaining graphs (`303` `K_3 ⊔ K_1` + `2` `K_3 ⊔ K_3` = `305` orbits) using Lean Theorem 25 (`EvenDense4Struct.lean`) with CaDiCaL LRAT + `lrat_check` + optional `CAKE_LPR`. Includes `--verify-data` (re-enumerates all `94` graphs, checks 1-to-1 bijection and orbit counts against `data/results_n12_reg8.jsonl.gz`, and runs the `--positive-control` `n = 12, k = 4` `K_3 ⊔ K_1` SAT + `check_witness` test). Run: `python3 certify_n12_reg8.py --verify-data` or `python3 certify_n12_reg8.py --jobs 4` |
| `smalltight.py` | Independent builder and verifier for the `2k`-regular `6k − 9` family `SmallTight.G k` (`k ≥ 4`, Theorem 23 in GRAPHS.md): verifies all `TrapObstruction` hypotheses for `k = 4..30`, dumps byte-for-byte Lean-matching witness records, and generates + verifies CaDiCaL LRAT UNSAT proofs via `lrat_check` and optional `CAKE_LPR` (`k = 4, 5, 6`). Run: `python3 smalltight.py --k-min 4 --k-max 30` |
| `kg.py` | `K(G)` for one graph: SAT search for a profile with no `k`-stable matching, with optional `--k`, `--cnf`, `--lrat` (`cadical --lrat --no-binary`), `--witness`, `--fix u,v,r` (fixed rank), and `--sym-order v:a,b,...` (twin-part symmetry breaking). `python3 kg.py K5 C7 K3,3,3` |
| `lrat_check.c` | Independent standalone C ASCII LRAT proof checker (RUP, RAT, deletions; shares no code with CaDiCaL or `kg.py`). Build: `cc -O3 -Wall -Wextra -o lrat_check lrat_check.c`; run: `./lrat_check f.cnf f.lrat` |
| `check_witness.c` | Independent standalone C exhaustive matching enumerator verifying stored lower-bound witness profiles (shares no code with `kg.py`). Build: `cc -O3 -Wall -Wextra -o check_witness check_witness.c`; run: `./check_witness data/r9_witnesses.txt` |
| `mono_indep.py` | Second independent implementation (reads `data/resultsN.jsonl.gz` directly) verifying connected-graph enumeration counts (`OEIS A001349`), exact vertex-cover distribution `τ(G)`, Conjecture A/B boundary counts (`degeneracy`, `fvs`, `oct`), monotonicity under edge/vertex deletion, minimal forbidden subgraphs, and `n = 8` embeddings (shares no code with `gen.py`, `mono.py`, `kg.py`). Run: `python3 mono_indep.py` |
| `enum_n11_max.py` | Exact enumeration of all `253` non-isomorphic edge-maximal `(n = 11, Δ ≤ 8)` graphs via the complement characterization (`H` edge-minimal with `δ(H) ≥ 2`), partitioning them into `6` 8-regular, `245` connected non-regular, and `2` disconnected graphs (`251` connected candidates), cross-checked on `c = 3..8` against `data/results3..8.jsonl.gz` |
| `gen.py` | All connected graphs with `n` vertices up to isomorphism. `python3 gen.py 7` writes `graphs7.txt` |
| `sweep.py` | `K(G)` for each graph of `graphsN.txt`, in parallel. `python3 sweep.py 7` writes `results7.jsonl` |
| `summ.py` | Table of the results by maximum degree. `python3 summ.py 5 6 7` |
| `mono.py` | Check of monotonicity under deletion of one edge or one vertex, and the minimal graphs for each value of `K`. `python3 mono.py 7` |
| `comp.py` | The same SAT search for the complement of a given graph (for dense graphs) |
| `tight.py`, `tight2.py` | The family `T_k` of GRAPHS.md, Section 4, with an exhaustive check that no `k`-stable matching exists. `python3 tight2.py 3` |

## Data and certificates in `data/`

- `data/resultsN.jsonl.gz`: the output of `sweep.py` for `N = 3, …, 8` (one line for each connected
  graph: edges, degrees, bipartite or not, `K`, and a profile with no `(K - 1)`-stable matching).
  `certify_all.py`, `mono_indep.py`, and `enum_n11_max.py` read the `.jsonl.gz` files directly;
  unpack them into this folder to use `summ.py` and `mono.py`.
- `data/r9_witnesses.txt`: `k = 3` witnesses for all four 6-regular 9-vertex graphs (`4,497`
  matchings verified by `./check_witness`).
- `data/sec11_witnesses.txt`: witnesses for all nine computed complete multipartite graphs in
  GRAPHS.md Section 11 (`7,015` matchings verified by `./check_witness`).
- `data/sharp_twohighdeg_k2.wit`: `k = 2` witness on 9 vertices showing sharpness of Theorem 8
  (`TwoHighDeg.lean`) at 3 high-degree vertices (`294` matchings verified by `./check_witness`).
- `data/results_n11.jsonl.gz`: full per-graph certification log produced directly by
  `python3 certify_n11.py --verify-enum --jobs 4` (at commit `fac02bf`) for all `251` connected
  edge-maximal `(n = 11, Δ ≤ 8)` graphs at `k = 4` (`251/251` `LRAT_UNSAT`, `18,359` cubes =
  `9,052 U + 2,049 TRI3 + 7,258 M4`, `1,185,296,837` verified LRAT clause additions via
  `./lrat_check`, `5,971.7 s` wall time on `2` jobs, `5,971.33 s` summed per-graph `elapsed_s`),
  proving `K(G) ≤ 4` for every graph on `≤ 11` vertices with `Δ(G) ≤ 8`. In a supervisor run of
  2026-11-30 with the public tools at `fac02bf`, 18,906 LRAT proofs covered the 18,359 cubes;
  `lrat_check` and `cake_lpr` (commit `033aad5`) accepted each proof. (The cube counts
  `9,052 U + 2,049 TRI3 + 7,258 M4 = 18,359` are fixed; in the updated `certify_n11.py`,
  wall-clock timeouts are replaced by deterministic CaDiCaL conflict limits `-c`, so the number
  of split cubes and the number of LRAT proofs are also fixed across runs.)
- `data/results_n12_reg8.jsonl.gz`: full per-graph certification log for all `88` non-claw-free
  `8`-regular `12`-vertex graphs at `k = 4` (`88/88` `LRAT_UNSAT`, `303` `K_3 ⊔ K_1` + `2`
  `K_3 ⊔ K_3` = `305` orbits, `97,934,219` LRAT clause additions, `305/305` verified by both
  `lrat_check` and `cake_lpr` commit `033aad5`, `675.1 s` wall time on `4` workers), together with
  the `6` claw-free cubic complements proved in Lean (`EvenDense4.lean`), settling all `94/94`
  `8`-regular `12`-vertex graphs (`K(G) ≤ 4`). Independently verified against from-scratch cubic
  enumeration and positive control by `python3 certify_n12_reg8.py --verify-data` (and re-runnable
  in full via `python3 certify_n12_reg8.py --jobs 4`).

The full LRAT archive (~1.3 GB compressed, covering all `875 = 550 + 308 + 14 + 3` LRAT proofs:
all `550` `n ≤ 7` proofs, all `308` non-LEAN edge-maximal `K ≤ 2` graphs on `n = 8`, all
`14` Section 9/11 UNSAT proofs, and `3` `SmallTight` proofs at `k = 4, 5, 6`) is not committed
to git for size reasons; run `python3 certify_all.py --jobs 4` (optionally with `CAKE_LPR` set)
to regenerate and LRAT-check all `875` proofs, all `11,874` witnesses (`11,859` census + `14`
extra + `SmallTight k = 4`), `SmallTight` `k = 4..30` trap hypotheses, and the `n = 9, k = 3`
positive control end-to-end (~100 s on 4 cores), run `python3 certify_sec9_11.py --jobs 4` for
just the `14` Section 9/11 proofs (~25 s on 4 cores), or regenerate any individual CNF + LRAT
proof via `python3 kg.py ... --k K [--fix u,v,r] [--sym-order v:a,b,...] --cnf out.cnf --lrat out.lrat`
followed by `./lrat_check out.cnf out.lrat`.

For 7 and 8 vertices `sweep.py` uses the bound `K(G) ≤ 3`, which follows from Part 1's upper bound
`K(K_7) ≤ 3`, `K(K_8) ≤ 3` and monotonicity (GRAPHS.md, Corollary 4).
