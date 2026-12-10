import json,sys
from collections import defaultdict
for name in sys.argv[1:]:
    try: R=json.load(open(f"ndl_{name}.json"))
    except Exception: print(name,"pending"); continue
    print("==",name)
    by=defaultdict(list)
    for r in R["square"]: by[(r["gl"],r["gh"])].append(r)
    for g,rs in by.items():
        a1=[r["after"].get("1") or r["after"].get(1) for r in rs]
        a1=[x for x in a1 if x]
        fs=[x[1] for x in a1]; tt=[x[0] for x in a1]
        print(f"  GF {g[0]}/{g[1]}: NDL at 15/21/30/39 m = {[r['ndl'] for r in rs if r['D'] in (15,21,30,39)]}; one minute past NDL: first stop {min(fs)}-{max(fs)} m, total stops {min(tt):.1f}-{max(tt):.1f} min")
    ml=R["multilevel"]; byg=defaultdict(list)
    for r in ml: byg[(r["gl"],r["gh"])].append(r)
    for g,rs in byg.items():
        deeper=[r for r in rs if r["fsd"]>r["D2"]+1e-9]
        ex=max(deeper,key=lambda r:r["fsd"]-r["D2"]) if deeper else None
        print(f"  multilevel GF {g[0]}/{g[1]}: first obligation with stop deeper than current depth {len(deeper)}/{len(rs)}", (f"e.g. {ex['D1']} m {ex['t1']} min then {ex['D2']} m {ex['t2']} min -> first stop {ex['fsd']} m" if ex else ""))
