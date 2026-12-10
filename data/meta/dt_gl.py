import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import sys,json
sys.path.insert(0,os.path.join(DRV,"decotengu","decotengu-0.14.1"))
import decotengu
out=open(os.path.join(DATA,"meta","decotengu_gl.jsonl"),'w')
for gh in (70,80,90):
  for D in range(18,61,3):
    for BT in range(10,91,10):
      for gl in (10,15,20,25,30,35,40,45,50):
        try:
          e=decotengu.create(); e.model.gf_low=gl/100; e.model.gf_high=gh/100; e.surface_pressure=1.0; e.add_gas(0,21)
          list(e.calculate(D,BT)); r=[(s.depth,s.time) for s in e.deco_table]
        except Exception: r=None
        out.write(json.dumps([gl,gh,D,BT,r])+"\n"); out.flush()
