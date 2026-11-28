import json, sys, collections
for N in sys.argv[1:]:
    rows = [json.loads(l) for l in open(f"results{N}.jsonl")]
    c = collections.Counter()
    for r in rows:
        c[(max(r["deg"]), r["bip"], r["K"])] += 1
    print(f"n={N}: {len(rows)} connected graphs")
    for key in sorted(c):
        print("   maxdeg=%d bipartite=%s K=%s : %d" % (key[0], key[1], key[2], c[key]))
