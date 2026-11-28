# Programs for the data in GRAPHS.md

These programs are not a part of the Lean proof. They need Python 3 and CaDiCaL (set the
environment variable `CADICAL` to the binary, or have `cadical` in `PATH`; a copy is in the `bin`
folder of each Lean 4 toolchain).

| File | Function |
|---|---|
| `kg.py` | `K(G)` for one graph: SAT search for a profile with no `k`-stable matching. Each SAT answer is checked again by exhaustive search over all matchings. `python3 kg.py K5 C7 K3,3,3` |
| `gen.py` | All connected graphs with `n` vertices up to isomorphism. `python3 gen.py 7` writes `graphs7.txt` |
| `sweep.py` | `K(G)` for each graph of `graphsN.txt`, in parallel. `python3 sweep.py 7` writes `results7.jsonl` |
| `summ.py` | Table of the results by maximum degree. `python3 summ.py 5 6 7` |
| `mono.py` | Check of monotonicity under deletion of one edge or one vertex, and the minimal graphs for each value of `K`. `python3 mono.py 7` |
| `comp.py` | The same SAT search for the complement of a given graph (for dense graphs) |
| `tight.py`, `tight2.py` | The family `T_k` of GRAPHS.md, Section 4, with an exhaustive check that no `k`-stable matching exists. `python3 tight2.py 3` |

`data/resultsN.jsonl.gz`: the output of `sweep.py` for `N = 3, …, 8` (one line for each connected
graph: edges, degrees, bipartite or not, `K`, and a profile with no `(K - 1)`-stable matching).
Unpack them into this folder to use `summ.py` and `mono.py`.

For 7 and 8 vertices `sweep.py` uses the bound `K(G) ≤ 3`, which follows from `K(K_7) = K(K_8) = 3`
and monotonicity (GRAPHS.md, Corollary 4).
