"""(i) counts with a tie tolerance of 1e-4 percentage points for risk_all.json; (ii) GF_high-only change 30/70 -> 30/100
on the same dives as the settings comparison."""
import sys, json, numpy as np
sys.path.insert(0,'../cert'); import model as M
from pdcs import profile
from pdcs_fast import risk
TOL=1e-4
A=json.load(open('risk_all.json'))
for kind in ('bt','gl'):
    rows=A[kind]; rev=[r for r in rows if r['b'][0]<r['a'][0]]
    for lab,sub in (('reversed',rev),('all',rows)):
        for mi,mn in ((2,'PLBX3'),(3,'LE1')):
            d=np.array([100*(r['b'][mi]-r['a'][mi]) for r in sub])
            print(f"{kind} {lab:8s} {mn:5s} n={len(d)} riskier {int((d>TOL).sum())} ties {int((abs(d)<=TOL).sum())} lower {int((d<-TOL).sum())}")
res=[]
for r in A['set']:
    D,BT=r['D'],r['BT']; s=M.plan(D,BT,0.3,1.0)
    if s is None: continue
    tot,fs,anc,stops=s; seg=profile(D,BT,stops,anc)
    base=r['r']['0.3/0.7']
    res.append((tot,base[0],risk(seg,'PLBX3',dt=0.1)-base[2],risk(seg,'LE1',dt=0.1)-base[3]))
res=np.array(res)
t=100*(res[:,0]-res[:,1])/res[:,1]
print(f"30/100 vs 30/70 (n={len(res)}): stop time change median {np.median(t):+.1f}% range {t.min():+.1f}..{t.max():+.1f}%")
for i,mn in ((2,'PLBX3'),(3,'LE1')):
    d=100*res[:,i]; print(f"  {mn}: dP median {np.median(d):+.3f} range {d.min():+.3f}..{d.max():+.3f}")
