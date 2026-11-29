# Programs for the data in GRAPHS.md

These programs are not a part of the Lean proof. They need Python 3, a C compiler (`cc`), and
CaDiCaL (set the environment variable `CADICAL` to the binary, or have `cadical` in `PATH`; a copy
is in the `bin` folder of each Lean 4 toolchain).

| File | Function |
|---|---|
| `certify_all.py` | One-command end-to-end verifier: compiles `check_witness.c` and `lrat_check.c`, verifies all `12,111` census graphs in `data/resultsN.jsonl.gz`, all `11,859` witnesses + extra witnesses in `data/`, all `550` non-LEAN `n ≤ 7` LRAT proofs, all `7,349` `n = 8` embeddings, and all `308` non-LEAN edge-maximal `n = 8` LRAT proofs. Run: `python3 certify_all.py --jobs 4` |
| `kg.py` | `K(G)` for one graph: SAT search for a profile with no `k`-stable matching, with optional `--k`, `--cnf`, `--lrat` (`cadical --lrat --no-binary`), and `--witness` export. `python3 kg.py K5 C7 K3,3,3` |
| `lrat_check.c` | Independent standalone C ASCII LRAT proof checker (RUP, RAT, deletions; shares no code with CaDiCaL or `kg.py`). Build: `cc -O3 -Wall -Wextra -o lrat_check lrat_check.c`; run: `./lrat_check f.cnf f.lrat` |
| `check_witness.c` | Independent standalone C exhaustive matching enumerator verifying stored lower-bound witness profiles (shares no code with `kg.py`). Build: `cc -O3 -Wall -Wextra -o check_witness check_witness.c`; run: `./check_witness data/r9_witnesses.txt` |
| `mono_indep.py` | Second independent implementation verifying connected-graph enumeration counts (`OEIS A001349`), exact vertex-cover distribution `τ(G)`, monotonicity under edge/vertex deletion, minimal forbidden subgraphs, and `n = 8` embeddings (shares no code with `gen.py`, `mono.py`, `kg.py`) |
| `enum_n11_max.py` | Exact enumeration of all `253` non-isomorphic edge-maximal `(n = 11, Δ ≤ 8)` graphs via the complement characterization (`H` edge-minimal with `δ(H) ≥ 2`), cross-checked on `c = 3..8` against `results3..8.jsonl` |
| `gen.py` | All connected graphs with `n` vertices up to isomorphism. `python3 gen.py 7` writes `graphs7.txt` |
| `sweep.py` | `K(G)` for each graph of `graphsN.txt`, in parallel. `python3 sweep.py 7` writes `results7.jsonl` |
| `summ.py` | Table of the results by maximum degree. `python3 summ.py 5 6 7` |
| `mono.py` | Check of monotonicity under deletion of one edge or one vertex, and the minimal graphs for each value of `K`. `python3 mono.py 7` |
| `comp.py` | The same SAT search for the complement of a given graph (for dense graphs) |
| `tight.py`, `tight2.py` | The family `T_k` of GRAPHS.md, Section 4, with an exhaustive check that no `k`-stable matching exists. `python3 tight2.py 3` |

## Data and certificates in `data/`

- `data/resultsN.jsonl.gz`: the output of `sweep.py` for `N = 3, …, 8` (one line for each connected
  graph: edges, degrees, bipartite or not, `K`, and a profile with no `(K - 1)`-stable matching).
  Unpack them into this folder to use `summ.py`, `mono.py`, and `mono_indep.py`.
- `data/r9_witnesses.txt`: `k = 3` witnesses for all four 6-regular 9-vertex graphs (`4,497`
  matchings verified by `./check_witness`).
- `data/sec11_witnesses.txt`: witnesses for all nine computed complete multipartite graphs in
  GRAPHS.md Section 11 (`7,015` matchings verified by `./check_witness`).
- `data/sharp_twohighdeg_k2.wit`: `k = 2` witness on 9 vertices showing sharpness of Theorem 8
  (`TwoHighDeg.lean`) at 3 high-degree vertices (`294` matchings verified by `./check_witness`).

The full LRAT archive (~1.3 GB compressed, covering all `550` non-LEAN `n ≤ 7` upper bounds,
all `308` non-LEAN edge-maximal `K ≤ 2` graphs on `n = 8`, and the Section 9/11 UNSAT proofs) is
not committed to git for size reasons; run `python3 certify_all.py --jobs 4` to regenerate and
LRAT-check every census certificate end-to-end (~75 s on 4 cores), or regenerate any individual
CNF + LRAT proof via `python3 kg.py ... --k K --cnf out.cnf --lrat out.lrat` followed by
`./lrat_check out.cnf out.lrat`.

For 7 and 8 vertices `sweep.py` uses the bound `K(G) ≤ 3`, which follows from Part 1's upper bound
`K(K_7) ≤ 3`, `K(K_8) ≤ 3` and monotonicity (GRAPHS.md, Corollary 4).
