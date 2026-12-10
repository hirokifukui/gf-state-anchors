import sys; sys.path.insert(0,'../cert')
import numpy as np, json
from model import plan
from pdcs import risk, profile
GFS=[(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7),(0.3,0.85),(0.5,0.8),(0.4,0.85)]
cache={}
def P(D,BT,lo,hi):
    key=(D,BT,lo,hi)
    if key not in cache:
        s=plan(D,BT,lo,hi)
        if s is None: cache[key]=None
        else:
            tot,fs,anc,stops=s
            r={m+'_'+v:risk(profile(D,BT,stops,anc),m,v,dt=0.1) for m in ('PLBX3','LE1') for v in ('h2o','dry','pfvg')}
            cache[key]=dict(tot=tot,anc=anc,stops=stops,**r)
    return cache[key]
out=[]
# bottom-time reversals
for lo,hi in GFS:
  for D in range(18,61,3):
    prev=None
    for BT in range(10,91):
      s=plan(D,BT,lo,hi)
      if s is None: prev=None; continue
      if prev and prev[0]>0 and s[0]<prev[0]:
        a=P(D,BT-1,lo,hi); b=P(D,BT,lo,hi)
        out.append(dict(kind='bt',D=D,BT=BT,lo=lo,hi=hi,light=a,heavy=b))
      prev=s
print('bt pairs',len(out)); sys.stdout.flush()
n_bt=len(out)
# GF_low lowered reversals (GF_low 10..50 step5, hi 70/80/90, BT step 10)
for hi in (0.7,0.8,0.9):
  for D in range(18,61,3):
    for BT in range(10,91,10):
      for lo in [x/100 for x in range(15,51,5)]:
        a=plan(D,BT,lo,hi); b=plan(D,BT,round(lo-0.05,2),hi)
        if a and b and a[0]>0 and b[0]<a[0]:
          out.append(dict(kind='gl',D=D,BT=BT,lo=lo,hi=hi,light=P(D,BT,lo,hi),heavy=P(D,BT,round(lo-0.05,2),hi)))
print('gl pairs',len(out)-n_bt)
json.dump(out,open('pairs.json','w'),default=float)
