#!/usr/bin/env python3
"""Summarize and audit results_n12_nonreg.jsonl.gz (or a batch results/part*.jsonl directory)."""
import argparse, gzip, json, os, re
from collections import Counter

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_GZ = os.path.join(TOOLS_DIR, "data", "results_n12_nonreg.jsonl.gz")
HEX64 = re.compile(r"^[0-9a-f]{64}$")

def iter_rows(gz_path, results_dir):
    if results_dir:
        for fn in sorted(os.listdir(results_dir)):
            if fn.endswith(".jsonl"):
                with open(os.path.join(results_dir, fn)) as f:
                    for line in f:
                        if line.strip():
                            yield json.loads(line)
    else:
        with gzip.open(gz_path, "rt", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    yield json.loads(line)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=DEFAULT_GZ)
    ap.add_argument("--results-dir", default=None)
    args = ap.parse_args()

    seen, verdicts, tot, modes = {}, Counter(), Counter(), Counter()
    by_s = {s: Counter() for s in range(1, 6)}
    t_sec = Counter()
    errors, zero_cubes, rows = [], [], []
    for r in iter_rows(args.data, args.results_dir):
        gid = r["gid"]
        if gid in seen:
            errors.append(f"dup {gid}")
        seen[gid] = r; rows.append(r)
        st = r["status"]; sv = r["s"]
        verdicts[st] += 1; by_s[sv]["graphs"] += 1; by_s[sv][st] += 1
        proofs = r.get("lrat_proofs", r.get("proofs", 0))
        adds = r.get("total_lrat_adds", r.get("clause_additions", 0))
        cpu = r.get("cpu_s", r.get("seconds", 0.0))
        for k, v in (("cubes", r["cubes"]), ("k3k1_cubes", r["k3k1_cubes"]), ("u_cubes", r["u_cubes"]),
                     ("proofs", proofs), ("lrat_checked", r["lrat_checked"]), ("cake_checked", r["cake_checked"]),
                     ("clause_additions", adds), ("split_cubes", r["split_cubes"])):
            tot[k] += v; by_s[sv][k] += v
        for k, v in (("cpu_s", cpu), ("sol_s", r["sol_s"]), ("lrat_s", r["lrat_s"]), ("cake_s", r["cake_s"])):
            t_sec[k] += v
        for m, c in r.get("modes_used", {}).items():
            modes[m] += c
        phs = r.get("proof_hashes", [])
        if st == "LRAT_UNSAT":
            if not (proofs >= r["cubes"] > 0 and r["lrat_checked"] == proofs == r["cake_checked"] == len(phs)):
                errors.append(f"{gid}: count mismatch")
            if sum(p.get("adds", 0) for p in phs) != adds:
                errors.append(f"{gid}: adds mismatch")
            if not all(p.get("cake") is True and HEX64.match(p.get("sha256", "")) for p in phs):
                errors.append(f"{gid}: bad proof_hashes")
        elif st == "LEAN_ZERO_CUBES":
            if not (r["cubes"] == 0 and proofs == 0 and phs == [] and adds == 0):
                errors.append(f"{gid}: invalid LEAN_ZERO_CUBES")
            zero_cubes.append(gid)
        else:
            errors.append(f"{gid}: unexpected status {st}")

    top_adds = max(rows, key=lambda r: r.get("total_lrat_adds", r.get("clause_additions", 0)))
    top_cpu = max(rows, key=lambda r: r.get("cpu_s", r.get("seconds", 0.0)))
    print(json.dumps({
        "rows": len(rows), "unique_gids": len(seen), "audit_errors": len(errors),
        "verdicts": dict(verdicts), "lean_zero_cubes": sorted(zero_cubes),
        "totals": dict(tot), "modes_used": dict(modes),
        "time_s": {k: round(v, 3) for k, v in t_sec.items()},
        "by_s": {str(s): dict(by_s[s]) for s in range(1, 6)},
        "max_by_adds": {"gid": top_adds["gid"], "adds": top_adds.get("total_lrat_adds", top_adds.get("clause_additions")), "cpu_s": top_adds.get("cpu_s", top_adds.get("seconds"))},
        "max_by_cpu": {"gid": top_cpu["gid"], "adds": top_cpu.get("total_lrat_adds", top_cpu.get("clause_additions")), "cpu_s": top_cpu.get("cpu_s", top_cpu.get("seconds"))},
    }, indent=2))
    if errors:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
