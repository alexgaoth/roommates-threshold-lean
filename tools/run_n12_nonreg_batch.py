#!/usr/bin/env python3
"""Certified partitioned batch runner for 16,275 open (n=12, Delta<=8) graphs at k=4.

Usage (from tools/, with optional CAKE_LPR environment variable set):
  python3 run_n12_nonreg_batch.py --part 0 --of 4 --results-dir results_n12_nonreg
  python3 run_n12_nonreg_batch.py --part 1 --of 4 --results-dir results_n12_nonreg
  python3 run_n12_nonreg_batch.py --part 2 --of 4 --results-dir results_n12_nonreg
  python3 run_n12_nonreg_batch.py --part 3 --of 4 --results-dir results_n12_nonreg

Design invariants:
  - Deterministic shuffle (seed=20261204) of the 16,275 open graphs (from --open-list or
    data/results_n12_nonreg.jsonl.gz) partitioned via idx % of == part: all parts have balanced
    s=1..5 workload, and the first 200 completed graphs are an unbiased stratified sample for
    ETA measurement.
  - Runs the 3-part positive control (end-to-end K_{3,3,3} u K_3 witness at n=12, k=3; direct
    k=4 K_3 u K_1 witness; and 1-hint-corrupted real K_5, k=3 LRAT proof rejected by lrat_check
    and, when CAKE_LPR is set, cake_lpr) at the start of EVERY part before solving any open graph.
  - Live-checks 100% of LRAT proofs with lrat_check and, when CAKE_LPR is set, HOL4-verified
    cake_lpr (checker_policy = "lrat_check+cake_lpr_all" when CAKE_LPR is set, else
    "lrat_check_only"; note that summarize_n12_nonreg.py --results-dir requires CAKE_LPR),
    records every proof's SHA-256 hash, and deletes each .cnf and .lrat file immediately after
    checking (deterministically reproducible with the same CaDiCaL binary, not archived on disk).
  - Deterministic conflict limits: max_conflicts=500000 (maximal matchings),
    all_conflicts=1000000 (all matchings), split_conflicts=1000000 (PM split).
  - UNKNOWN stays UNKNOWN (never upgraded to UNSAT).
  - Resumable: reads <results-dir>/part<i>.jsonl on startup and skips already-recorded gids
    (with --retry-unknown, atomically rewrites part<i>.jsonl without prior UNKNOWN rows under
    the part lock before opening for append).
  - Clean stop: checks <results-dir>/STOP before each graph and exits 0 cleanly if present.
  - Witness stop: if any graph returns SAT_WITNESS (verified by check_witness), writes
    <results-dir>/WITNESS_FOUND.json and <results-dir>/STOP and exits 0 immediately.
"""
import argparse
import datetime
import fcntl
import gzip
import json
import os
import random
import sys
import tempfile
import time

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(TOOLS_DIR, "data", "results_n12_nonreg.jsonl.gz")
SHUFFLE_SEED = 20261204
REPLAY_SEED = 20261205
REPLAY_STRATA_EXTRA = {1: 15, 2: 35, 3: 40, 4: 15}

if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)
import certify_n11 as cn11
import certify_n12_nonreg as cf4


def acquire_part_lock(results_dir, part):
    """Acquire a non-blocking exclusive flock for part<i> to prevent concurrent duplicate workers."""
    lock_path = os.path.join(results_dir, f"part{part}.lock")
    lock_fd = os.open(lock_path, os.O_WRONLY | os.O_CREAT, 0o644)
    try:
        fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError as exc:
        os.close(lock_fd)
        raise RuntimeError(f"Another worker already holds lock {lock_path}") from exc
    os.ftruncate(lock_fd, 0)
    os.write(lock_fd, f"pid={os.getpid()} ts={utc_now()}\n".encode("utf-8"))
    os.fsync(lock_fd)
    return lock_fd


def load_done_gids(out_path, retry_unknown=False):
    """Read completed gids from JSONL; with retry_unknown=True, UNKNOWN rows are eligible for retry."""
    status_by_gid = {}
    if os.path.exists(out_path):
        with open(out_path) as f:
            for lineno, line in enumerate(f, 1):
                s = line.strip()
                if not s:
                    continue
                try:
                    rec = json.loads(s)
                    status_by_gid[rec["gid"]] = rec.get("status")
                except Exception as exc:
                    raise RuntimeError(f"Corrupt JSONL line {lineno} in {out_path}: {exc}") from exc
    if retry_unknown:
        return {gid for gid, st in status_by_gid.items() if st != "UNKNOWN"}
    return set(status_by_gid.keys())


def strip_unknown_rows(out_path):
    """Atomically rewrite out_path without UNKNOWN rows (temp file in same dir, fsync, os.replace).
    If out_path does not exist or contains no UNKNOWN rows, leaves out_path untouched and returns 0."""
    if not os.path.exists(out_path):
        return 0
    kept_lines = []
    removed = 0
    with open(out_path, "r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s:
                continue
            try:
                rec = json.loads(s)
            except Exception as exc:
                raise RuntimeError(f"Corrupt JSONL line {lineno} in {out_path}: {exc}") from exc
            if rec.get("status") == "UNKNOWN":
                removed += 1
            else:
                kept_lines.append(line if line.endswith("\n") else line + "\n")
    if removed == 0:
        return 0
    parent_dir = os.path.dirname(os.path.abspath(out_path))
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=parent_dir,
            prefix=f".{os.path.basename(out_path)}.tmp.",
            delete=False,
        ) as tf:
            tmp_path = tf.name
            tf.writelines(kept_lines)
            tf.flush()
            os.fsync(tf.fileno())
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, out_path)
        tmp_path = None
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.unlink(tmp_path)
    return removed


def write_jsonl_record(fd, rec):
    """Write one complete JSONL record via unbuffered O_APPEND os.write + fsync."""
    data = (json.dumps(rec) + "\n").encode("utf-8")
    view = memoryview(data)
    written = 0
    while written < len(data):
        n = os.write(fd, view[written:])
        if n <= 0:
            raise OSError("Short/zero os.write while appending JSONL record")
        written += n
    os.fsync(fd)


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def load_partition(part, of, open_list=None, data_gz=DEFAULT_DATA, replay_sample=False):
    if replay_sample:
        recs = []
        with gzip.open(data_gz, "rt", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    recs.append(json.loads(line))
        recs.sort(key=lambda r: r["gid"])
        by_gid = {r["gid"]: r for r in recs}
        s5 = [r["gid"] for r in recs if r["s"] == 5]
        top10 = [r["gid"] for r in sorted(recs, key=lambda r: (-r["total_lrat_adds"], r["gid"]))[:10]]
        chosen = set(s5) | set(top10)
        rng = random.Random(REPLAY_SEED)
        for sv in (1, 2, 3, 4):
            pool = [r["gid"] for r in recs if r["s"] == sv and r["gid"] not in chosen]
            chosen.update(rng.sample(pool, REPLAY_STRATA_EXTRA[sv]))
        loads = [0.0] * of
        buckets = [[] for _ in range(of)]
        for gid in sorted(chosen, key=lambda g: (-by_gid[g]["cpu_s"], g)):
            w = min(range(of), key=lambda i: loads[i])
            r = by_gid[gid]
            buckets[w].append((gid, r["s"], [tuple(e) for e in r["h_edges"]]))
            loads[w] += r["cpu_s"]
        return buckets[part], len(chosen)

    rows = []
    if open_list:
        with open(open_list) as f:
            for line in f:
                p = line.strip().split()
                if p:
                    rows.append((p[0], int(p[1]), [tuple(map(int, t.split("-"))) for t in p[2:]]))
    else:
        with gzip.open(data_gz, "rt", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    rows.append((r["gid"], r["s"], [tuple(e) for e in r["h_edges"]]))
    rng = random.Random(SHUFFLE_SEED)
    rng.shuffle(rows)
    return [r for idx, r in enumerate(rows) if idx % of == part], len(rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", type=int, required=True)
    ap.add_argument("--of", type=int, default=4)
    ap.add_argument("--max-conflicts", type=int, default=500000)
    ap.add_argument("--all-conflicts", type=int, default=1000000)
    ap.add_argument("--split-conflicts", type=int, default=1000000)
    ap.add_argument("--cake-mode", choices=["all", "none"], default=("all" if cf4.CAKE_LPR else "none"))
    ap.add_argument("--open-list", default=None)
    ap.add_argument("--data", default=DEFAULT_DATA)
    ap.add_argument("--results-dir", default="results_n12_nonreg")
    ap.add_argument("--replay-sample", action="store_true")
    ap.add_argument("--retry-unknown", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    assert 0 <= args.part < args.of, f"Invalid part {args.part} of {args.of}"
    if args.cake_mode == "all" and not cf4.CAKE_LPR:
        raise RuntimeError("--cake-mode all requires CAKE_LPR environment variable to be set")
    os.makedirs(args.results_dir, exist_ok=True)
    out_path = os.path.join(args.results_dir, f"part{args.part}.jsonl")
    stop_file = os.path.join(args.results_dir, "STOP")

    part_rows, total_open = load_partition(
        args.part, args.of, open_list=args.open_list, data_gz=args.data, replay_sample=args.replay_sample
    )
    if args.dry_run:
        by_s = {}
        for _, s_val, _ in part_rows:
            by_s[s_val] = by_s.get(s_val, 0) + 1
        print(f"DRY-RUN part={args.part}/{args.of}: {len(part_rows)}/{total_open} graphs, by_s={dict(sorted(by_s.items()))}")
        return

    print(
        f"[{utc_now()}] n12-nonreg-part{args.part} starting (pid={os.getpid()}): "
        f"{len(part_rows)}/{total_open} graphs, cake_mode={args.cake_mode}, "
        f"limits=({args.max_conflicts},{args.all_conflicts},{args.split_conflicts}), out={out_path}",
        flush=True,
    )

    cn11.ensure_binaries()
    lock_fd = acquire_part_lock(args.results_dir, args.part)
    try:
        # Mandatory positive control at start of EVERY part
        pc = cf4.run_positive_control(run_cake=(args.cake_mode == "all"))
        print(f"[{utc_now()}] n12-nonreg-part{args.part} POSITIVE CONTROL PASS: {json.dumps(pc)}", flush=True)

        removed_unknown = strip_unknown_rows(out_path) if args.retry_unknown else 0
        done_gids = load_done_gids(out_path, retry_unknown=args.retry_unknown)
        todo = [r for r in part_rows if r[0] not in done_gids]
        print(
            f"[{utc_now()}] n12-nonreg-part{args.part} resume state: {len(done_gids)} already done, {len(todo)} remaining (retry_unknown={args.retry_unknown}, removed_unknown={removed_unknown}).",
            flush=True,
        )

        checker_policy = "lrat_check+cake_lpr_all" if args.cake_mode == "all" else "lrat_check_only"
        t_start = time.time()
        n_run = 0
        counts = {"LRAT_UNSAT": 0, "LEAN_ZERO_CUBES": 0, "SAT_WITNESS": 0, "UNKNOWN": 0}

        out_fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        try:
            for gid, s_val, he in todo:
                if os.path.exists(stop_file):
                    print(
                        f"[{utc_now()}] n12-nonreg-part{args.part} detected {stop_file}; stopping cleanly after {n_run} graphs this run.",
                        flush=True,
                    )
                    return

                rec = cf4.certify_graph_enhanced(
                    gid,
                    he,
                    out_dir=args.results_dir,
                    max_conflicts=args.max_conflicts,
                    all_conflicts=args.all_conflicts,
                    split_conflicts=args.split_conflicts,
                    cake_mode=args.cake_mode,
                )
                rec["part"] = args.part
                rec["of"] = args.of
                rec["checker_policy"] = checker_policy
                rec["positive_control_ok"] = True
                rec["ts_utc"] = utc_now()

                write_jsonl_record(out_fd, rec)

                n_run += 1
                st = rec["status"]
                counts[st] = counts.get(st, 0) + 1

                if st == "SAT_WITNESS":
                    wsummary = {
                        "ts_utc": utc_now(),
                        "gid": gid,
                        "part": args.part,
                        "witness_path": rec.get("witness_path"),
                        "check_witness_out": rec.get("check_witness_out"),
                    }
                    with open(os.path.join(args.results_dir, "WITNESS_FOUND.json"), "w") as wf:
                        json.dump(wsummary, wf, indent=2)
                    with open(stop_file, "w") as sf:
                        sf.write(f"STOP: verified witness found on {gid} by part {args.part} at {utc_now()}\n")
                    print(
                        f"[{utc_now()}] n12-nonreg-part{args.part} VERIFIED WITNESS FOUND: {json.dumps(wsummary)}",
                        flush=True,
                    )
                    return

                if n_run <= 10 or n_run % 25 == 0 or st != "LRAT_UNSAT":
                    elapsed = time.time() - t_start
                    rate_hr = n_run / (elapsed / 3600.0) if elapsed > 0 else 0.0
                    rem_n = len(todo) - n_run
                    eta_h = rem_n / rate_hr if rate_hr > 0 else 0.0
                    print(
                        f"[{utc_now()}] part{args.part} [{len(done_gids)+n_run}/{len(part_rows)}] "
                        f"{gid} s={s_val} {st} cubes={rec.get('cubes',0)} proofs={rec.get('proofs',0)} "
                        f"adds={rec.get('clause_additions',0):,} t={rec['seconds']:.1f}s "
                        f"(cake={rec.get('cake_s',0.0):.1f}s) rate={rate_hr:.1f}/hr eta={eta_h:.1f}h "
                        f"counts={counts}",
                        flush=True,
                    )
        finally:
            os.close(out_fd)

        print(
            f"[{utc_now()}] n12-nonreg-part{args.part} COMPLETE: {len(part_rows)}/{len(part_rows)} graphs in {time.time()-t_start:.1f}s; counts={counts}",
            flush=True,
        )
    finally:
        fcntl.flock(lock_fd, fcntl.LOCK_UN)
        os.close(lock_fd)


if __name__ == "__main__":
    main()
