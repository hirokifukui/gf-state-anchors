import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import sys, logging
sys.path.insert(0,os.path.join(DRV,"decotengu","decotengu-0.14.1"))
import decotengu
def run(D,BT,gl,gh):
    e=decotengu.create()
    e.model.gf_low=gl/100; e.model.gf_high=gh/100
    e.surface_pressure=1.0  # bar
    e.add_gas(0,21)
    list(e.calculate(D,BT))
    return sum(s.time for s in e.deco_table), [(s.depth,s.time) for s in e.deco_table]
G=[(55,70)]
ex=[];n=0
for gl,gh in G:
  for D in range(15,55,3):
    prev=None
    for BT in range(5,91,1):
      try: cur=run(D,BT,gl,gh)
      except Exception as ex_: cur=None
      if prev and cur and cur[0]<prev[0]-1e-9: ex.append((round(prev[0]-cur[0],2),gl,gh,D,BT,prev,cur))
      prev=cur; n+=1
print(n,len(ex))
ex.sort(key=lambda e:-e[0])
for e in ex[:10]: print(e)
