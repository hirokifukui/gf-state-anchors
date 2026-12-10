import json,sys
from collections import defaultdict
for name in sys.argv[1:]:
    try: R=json.load(open(f"ndlf_{name}.json"))
    except Exception: print(name,"pending"); continue
    print("==",name)
    by=defaultdict(list)
    for r in R["square"]: by[(r["gl"],r["gh"])].append(r)
    for g,rs in by.items():
        a=[r["after"][0] for r in rs if r["after"][0]]
        fs=[x[1] for x in a]; tt=[x[0] for x in a]
        a5=[r["after"][2] for r in rs if r["after"][2]]
        print(f"  GF {g[0]}/{g[1]}: NDL 15/21/30/39 m = {[r['ndl'] for r in rs if r['D'] in (15,21,30,39)]}; 1 min past NDL: first stop {min(fs):g}-{max(fs):g} m, stops {min(tt):.1f}-{max(tt):.1f} min; 5 min past: first stop up to {max(x[1] for x in a5):g} m, stops up to {max(x[0] for x in a5):.1f} min")
    byg=defaultdict(list)
    for r in R["multilevel"]: byg[(r["gl"],r["gh"])].append(r)
    for g,rs in byg.items():
        deeper=[r for r in rs if r["fsd"]>r["D2"]+1e-9]
        print(f"  multilevel GF {g[0]}/{g[1]}: stop deeper than current depth at first obligation {len(deeper)}/{len(rs)}; first stops {sorted(set(r['fsd'] for r in rs))}")
