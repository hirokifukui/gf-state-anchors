import sys; sys.path.insert(0,'../cert')
import numpy as np, json
import model as M
from pdcs import risk, profile
def plan_fixed(D,BT,lo,hi,anc):
    P=np.full(16,M.q(0)); P=M.hold(P,D,BT); z=anc; stops=[]; tot=0
    # start at anchor if needed: descend? anchor deeper than first stop: start at first required stop <= anc
    while z>0:
        nz=z-3; d=0
        while not np.all(P<=M.tol(nz,M.gfz(nz,anc,lo,hi))):
            P=M.hold(P,z,1); d+=1
            if d>2000: return None
        stops.append(d); tot+=d; z=nz
    # strip leading zero stops (no time spent)
    return tot,anc,stops
res={}
for D in (21,24,30,36,45):
  rows=[]
  for BT in range(10,121,1):
    r={}
    s=M.plan(D,BT,0.3,0.7)
    if s: r['first']=(s[0],s[2],risk(profile(D,BT,s[3],s[2]),dt=0.1))
    f=plan_fixed(D,BT,0.3,0.7,min(21,D-3 if D%3==0 else 3*((D-1)//3)))
    if f: r['fixed21']=(f[0],f[1],risk(profile(D,BT,f[2],f[1]),dt=0.1))
    for g in (0.55,0.7):
      s=M.plan(D,BT,g,g)
      if s: r['single%d'%round(100*g)]=(s[0],s[2],risk(profile(D,BT,s[3],s[2]),dt=0.1))
    rows.append((BT,r))
  res[D]=rows
  print(D,'done',flush=True)
json.dump(res,open('curves.json','w'))
