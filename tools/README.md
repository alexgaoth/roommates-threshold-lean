# Programs for the data in GRAPHS.md

These programs are not a part of the Lean proof. They need Python 3, a C compiler (`cc`), and
CaDiCaL (set the environment variable `CADICAL` to the binary, or have `cadical` in `PATH`; a copy
is in the `bin` folder of each Lean 4 toolchain).

**Optional second LRAT checker (`cake_lpr`).** Set the environment variable `CAKE_LPR` to the
path of the formally verified CakeML LRAT checker `cake_lpr`
([github.com/tanyongkiam/cake_lpr](https://github.com/tanyongkiam/cake_lpr), e.g., commit
`033aad5`). When `CAKE_LPR` is set, `certify_all.py`, `certify_sec9_11.py`, `certify_n11.py`,
`certify_n12_reg8.py`, `certify_n12_nonreg.py`, `run_n12_nonreg_batch.py`, `smalltight.py`, and `interlocking.py` check every LRAT proof with **both** `lrat_check` and
`cake_lpr`. Because `cake_lpr` exits with code `0` even on rejected proofs, every script accepts
a proof only when `cake_lpr` exits `0` **and** prints the exact stdout line `s VERIFIED UNSAT`.

| File | Function |
|---|---|
| `certify_all.py` | One-command end-to-end verifier (11 steps): compiles `check_witness.c` and `lrat_check.c`, verifies all `12,111` census graphs in `data/resultsN.jsonl.gz`, all `11,859` census witnesses + `14` extra witnesses in `data/`, all `550` `n ≤ 7` LRAT proofs (`70` `K = 1` also covered by `Bipartite.lean`, `216` `K = 2` also covered by `TwoHighDeg.lean`, `264` LRAT-only `K = 2`; `444` omitted graphs covered by `Upper.lean`, `VertexCover.lean`, `Card.lean`), all `7,349` `n = 8` embeddings, all `308` non-LEAN edge-maximal `n = 8` LRAT proofs, all `14` Section 9/11 LRAT proofs (calling `certify_sec9_11.py`), the `6k − 9` family (`smalltight.py`: `k = 4..30` trap hypotheses, `k = 4` `check_witness`, `k = 4, 5, 6` LRAT), the `n = 9, k = 3` positive control (`certify_n11.py` on all four 6-regular 9-vertex graphs in both default and `--force-tri3` modes), step `[10/11]` verifying the `94/94` `8`-regular `12`-vertex data log and `n = 12, k = 4` positive control (`certify_n12_reg8.py --verify-data`), and step `[11/11]` verifying the `6k − 11` interlocking family (`interlocking.py`: `k = 4` and `k = 6..30` interlocking trap hypotheses, `k = 4` `check_witness` [`88,973` matchings], `k = 4, 6` LRAT). Respects `CAKE_LPR`. Run: `python3 certify_all.py --jobs 4` |
| `certify_sec9_11.py` | Standalone verifier for all `14` Section 9 and Section 11 LRAT proofs (`8` explicit fixed-shape 11-vertex 8-regular probes at `k = 4`, plus `6` complete multipartite upper bounds at `k = 3`: `3` plain CNF and `3` with twin-part automorphism symmetry breaking). Respects `CAKE_LPR`. Run: `python3 certify_sec9_11.py --jobs 4` |
| `certify_n11.py` | Generalized LRAT-certified cube-and-conquer verifier for any `(n, k)` graph with `Δ(G) ≤ 2k` (`--n`, `--k`, `--comp-cycles`, `--h-edges`, `--force-tri3`), plus the batch verifier and independent subdivided-multigraph + Weisfeiler–Lehman enumerator cross-check (`--verify-enum`) for all `251` connected edge-maximal `(n = 11, Δ ≤ 8)` graphs at `k = 4` (soundness proved in `RoommatesGraph/MaxDegBound.lean`). Uses deterministic CaDiCaL conflict limits (`-c`, default `--tri3-conflicts 100000 --u-conflicts 500000`) rather than wall-clock seconds, so cube counts (`9,052 U + 2,049 TRI3 + 7,258 M4 = 18,359` at `n = 11, k = 4`), `split_cubes`, and `lrat_proofs` are fixed across runs. Respects `CAKE_LPR` and records `lrat_proofs`, `split_cubes`, and `cake_lpr_checked` in every output row. Run: `python3 certify_n11.py --verify-enum --jobs 4` |
| `certify_n12_reg8.py` | Self-contained enumerator and LRAT verifier for all `94` `8`-regular `12`-vertex graphs (`85` connected + `9` disconnected cubic complements, OEIS `A002851`) at `k = 4`: splits out the `6` claw-free cubic complements proved in Lean (`EvenDense4.lean`) and certifies all `88` remaining graphs (`303` `K_3 ⊔ K_1` + `2` `K_3 ⊔ K_3` = `305` orbits) using Lean Theorem 25 (`EvenDense4Struct.lean`) with CaDiCaL LRAT + `lrat_check` + optional `CAKE_LPR`. Includes `--verify-data` (re-enumerates all `94` graphs, checks 1-to-1 bijection and orbit counts against `data/results_n12_reg8.jsonl.gz`, and runs the `--positive-control` `n = 12, k = 4` `K_3 ⊔ K_1` SAT + `check_witness` test). Run: `python3 certify_n12_reg8.py --verify-data` or `python3 certify_n12_reg8.py --jobs 4` |
| `certify_n12_nonreg.py` | LRAT cube-and-conquer verifier for the `16,275` connected non-regular edge-maximal `(n = 12, Δ ≤ 8)` graphs at `k = 4`, using structural pruning proved in Lean (`MaxDegBound.lean`, `Tri3Bound.lean`, `EvenDense5.lean`, `EvenDense4Struct.lean`, and single-profile `Aut(G)` transport following `Transport.lean`). Uses deterministic CaDiCaL (`2.1.2`) conflict limits (`-c 500000` on maximal matchings, escalating to `-c 1000000` on all matchings and deterministic PM splits), live-checks every LRAT proof with `lrat_check` and optional `CAKE_LPR` (`cake_lpr` commit `033aad5`; without `CAKE_LPR`, checks with `lrat_check` only), logs each proof's SHA-256 hash, and deletes temporary `.cnf`/`.lrat` files afterward. Includes a 3-part positive control (`K_{3,3,3} ⊔ K_3` end-to-end at `n = 12, k = 3`, direct `k = 4` `K_3 ⊔ K_1` witness, and 1-hint corruption of a real `K_5, k = 3` UNSAT LRAT proof). Run positive control: `python3 certify_n12_nonreg.py --positive-control`. Run one graph and verify SHA-256 proof hashes against `data/results_n12_nonreg.jsonl.gz` (optionally with `CAKE_LPR` set): `python3 certify_n12_nonreg.py --gid n12_nr_00100` |
| `run_n12_nonreg_batch.py` | Resumable, `flock`-locked partitioned batch runner for all `16,275` open graphs (`--part i --of 4`, deterministic shuffle `seed = 20261204`, unbuffered `O_APPEND` JSONL writes, optional `--retry-unknown` which atomically strips prior `UNKNOWN` rows under lock before appending, clean stop on `STOP` file) and for the fixed-seed `120`-graph replay sample (`--replay-sample`, `seed = 20261205`: all `5` graphs of `s = 5`, top `10` by clause additions, `105` stratified across `s = 1..4`). Without `CAKE_LPR` set, defaults to `--cake-mode none` (`lrat_check` only). Full dual-checked batch (`4` cores on an Apple M5 Pro (15 cores, 48 GiB RAM), `lrat_check` + `cake_lpr` commit `033aad5`, `41.8` hours wall time): with `CAKE_LPR` set, run `python3 run_n12_nonreg_batch.py --part <i> --of 4 --results-dir results_n12_nonreg` for `i = 0, 1, 2, 3`. Replay sample (`4` cores, ~`86` minutes wall time): add `--replay-sample --results-dir replay_n12_nonreg` |
| `enum_n12_methodA.c`, `enum_n12_methodB.c` | Two independently written C enumerators for all `16,393` non-isomorphic edge-maximal `(n = 12, Δ ≤ 8)` graphs via opposite complement search orders (`δ(H) ≥ 3`, independent set `S = {v : deg_H(v) ≥ 4}` of size `s ∈ {0..5}`), cross-checked for exact canonical set identity. Build: `cc -O3 -Wall -Wextra -o enum_n12_methodA enum_n12_methodA.c` and `cc -O3 -Wall -Wextra -o enum_n12_methodB enum_n12_methodB.c`; run and cross-check: `./enum_n12_methodA n12_edge_max_A.txt && ./enum_n12_methodB n12_edge_max_A.txt` |
| `classify_n12.py` | Classifies the `16,393` enumerated edge-maximal `(n = 12, Δ ≤ 8)` graphs into `94` regular (`s = 0`), `8` disconnected, `15` covered by Lean Theorem 28 (`EvenDense5.lean`), `1` covered by Lean Theorem 31 only (`EvenBipartiteJoin.lean`), and `16,275` open connected non-regular graphs. Run: `python3 classify_n12.py --in n12_edge_max_A.txt --out-open open_graphs.txt --out-summary classification_summary.json` |
| `summarize_n12_nonreg.py` | Programmatic audit and summary verifier for `data/results_n12_nonreg.jsonl.gz` (or a `CAKE_LPR`-enabled `part*.jsonl` directory): verifies exact counts, per-proof 64-hex SHA-256 entries, `cake_lpr` flags (`--results-dir` requires `cake_lpr` checks on every `LRAT_UNSAT` row), clause-addition sums, and `LEAN_ZERO_CUBES` invariants. Run: `python3 summarize_n12_nonreg.py` |
| `smalltight.py` | Independent builder and verifier for the `2k`-regular `6k − 9` family `SmallTight.G k` (`k ≥ 4`, Theorem 23 in GRAPHS.md): verifies all `TrapObstruction` hypotheses for `k = 4..30`, dumps byte-for-byte Lean-matching witness records, and generates + verifies CaDiCaL LRAT UNSAT proofs via `lrat_check` and optional `CAKE_LPR` (`k = 4, 5, 6`). Run: `python3 smalltight.py --k-min 4 --k-max 30` |
| `interlocking.py` | Independent builder and verifier for the `2k`-regular `6k − 11` interlocking family `InterlockingTight.G k` (`k = 4` and `k ≥ 6`, Theorem 60 in GRAPHS.md): verifies all `not_isKStable_of_interlocking_traps` hypotheses for `k = 4` and `k = 6..30`, dumps byte-for-byte Lean-matching witness records (`k = 4` gives `88,973` matchings verified by `check_witness`), and generates + verifies CaDiCaL LRAT UNSAT proofs via `lrat_check` and optional `CAKE_LPR` (`k = 4, 6`). Run: `python3 interlocking.py --k-max 30` |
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
- `data/results_n12_nonreg.jsonl.gz`: full per-graph certification log (`15,323,513` bytes, `14.614 MiB`, SHA-256 `ee5e55809b7e15031c90ce37070f7a51651e7d5fe35728a0c7b99df2ad2877ba`) for all `16,275` open connected non-regular edge-maximal `(n = 12, Δ ≤ 8)` graphs at `k = 4`: `16,272` `LRAT_UNSAT` (`306,976` cubes = `208,224 K_3 ⊔ K_1 + 98,752 U`; `82` cube splits; `310,243` LRAT proofs; `22,596,396,645` verified LRAT clause additions, all `310,243/310,243` live-checked during the batch run by both `lrat_check` and HOL4-verified `cake_lpr` commit `033aad5`, with every proof's SHA-256 hash recorded and temporary `.cnf`/`.lrat` files deleted; deterministically reproducible with CaDiCaL `2.1.2`, not archived on disk) plus `3` `LEAN_ZERO_CUBES` (`n12_nr_00470`, `n12_nr_01426`, `n12_nr_01479`, where every even subset `|U| ≥ 4` is eliminated directly by `MaxDegBound.lean` + `Tri3Bound.lean` + `EvenDense5.lean`, and independently checked `LRAT_UNSAT` by plain `certify_n11.py`). Note that the `3` `LEAN_ZERO_CUBES` rows have `0` LRAT proofs (`cubes = 0`, `lrat_proofs = 0`, `cake_checked = 0`) and therefore record `cake_lpr_checked: false`, whereas all `16,272` `LRAT_UNSAT` rows (all `310,243/310,243` proofs) record `cake_lpr_checked: true`. Full batch runtime: `41.8` hours wall time on `4` cores of an Apple M5 Pro (15 cores, 48 GiB RAM) (`580,491.801 s` = `161.25` CPU-hours: `297,585.609 s` CaDiCaL `2.1.2`, `116,250.316 s` `lrat_check`, `162,266.856 s` `cake_lpr` commit `033aad5`). Re-check the summary with `python3 summarize_n12_nonreg.py`, re-verify any single graph with `python3 certify_n12_nonreg.py --gid <gid>` (optionally with `CAKE_LPR` set), or run the batch with `python3 run_n12_nonreg_batch.py --part <i> --of 4 --results-dir results_n12_nonreg` (add `--replay-sample` for the `120`-graph sample; set `CAKE_LPR` for dual checking and for `summarize_n12_nonreg.py --results-dir`).

The full LRAT archive (~1.3 GB compressed, covering all `877 = 550 + 308 + 14 + 3 + 2` LRAT proofs:
all `550` `n ≤ 7` proofs, all `308` non-LEAN edge-maximal `K ≤ 2` graphs on `n = 8`, all
`14` Section 9/11 UNSAT proofs, `3` `SmallTight` proofs at `k = 4, 5, 6`, and `2` `InterlockingTight`
proofs at `k = 4, 6`) is not committed
to git for size reasons; run `python3 certify_all.py --jobs 4` (optionally with `CAKE_LPR` set)
to regenerate and LRAT-check all `877` proofs, all `11,875` witnesses (`11,859` census + `14`
extra + `SmallTight k = 4` + `InterlockingTight k = 4`), `SmallTight` `k = 4..30` and
`InterlockingTight` `k = 4, 6..30` trap hypotheses, the `n = 9, k = 3` positive control, and the
`n = 12` `8`-regular verification end-to-end (~110 s on 4 cores), run `python3 certify_sec9_11.py --jobs 4` for
just the `14` Section 9/11 proofs (~25 s on 4 cores), or regenerate any individual CNF + LRAT
proof via `python3 kg.py ... --k K [--fix u,v,r] [--sym-order v:a,b,...] --cnf out.cnf --lrat out.lrat`
followed by `./lrat_check out.cnf out.lrat`.

For 7 and 8 vertices `sweep.py` uses the bound `K(G) ≤ 3`, which follows from Part 1's upper bound
`K(K_7) ≤ 3`, `K(K_8) ≤ 3` and monotonicity (GRAPHS.md, Corollary 4).
