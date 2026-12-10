import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import sys
sys.path.insert(0,os.path.join(DRV,"decotengu","decotengu-0.14.1"))
import decotengu
def run(D,BT,gl,gh):
    e=decotengu.create(); e.model.gf_low=gl/100; e.model.gf_high=gh/100
    e.surface_pressure=1.0; e.add_gas(0,21); list(e.calculate(D,BT))
    return sum(s.time for s in e.deco_table)
G=((30,70),(55,70),(55,55),(70,70))
for gl,gh in G:
    R={}
    for D in range(15,55,3):
        for BT in range(5,121):
            try: R[(D,BT)]=run(D,BT,gl,gh)
            except Exception: pass
    pairs=[(D,BT) for (D,BT) in R if (D,BT-1) in R]
    rev=sorted([(round(R[(D,BT-1)]-R[(D,BT)],2),D,BT) for D,BT in pairs if R[(D,BT)]<R[(D,BT-1)]-1e-9],reverse=True)
    print(f"DecoTengu GF {gl}/{gh}: runs {len(R)} pairs {len(pairs)} reversals {len(rev)} max {rev[0][0] if rev else 0} top {rev[:3]}",flush=True)
