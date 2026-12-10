"""All risk analyses for §5/§6, reference planner tc/model.py (first-stop anchor, 3 m grid, whole minutes),
PLBX3 and LE1 via pdcs_fast (validated). Output: risk_all.json + printed summary."""
import sys, json, numpy as np
sys.path.insert(0,'../cert')
import model as M
from pdcs import profile
from pdcs_fast import risk
GFS=[(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7),(0.3,0.85),(0.5,0.8),(0.4,0.85)]
C={}
def ev(D,BT,lo,hi):
    key=(D,BT,lo,hi)
    if key not in C:
        s=M.plan(D,BT,lo,hi)
        if s is None: C[key]=None
        else:
            tot,fs,anc,stops=s; seg=profile(D,BT,stops,anc)
            C[key]=(tot,anc,risk(seg,'PLBX3',dt=0.1),risk(seg,'LE1',dt=0.1))
    return C[key]
def stratum(t): return 'le60' if t<=60 else ('60to180' if t<=180 else 'gt180')
out={'bt':[],'gl':[],'set':[]}
for lo,hi in GFS:
  for D in range(18,61,3):
    for BT in range(11,91):
      a=ev(D,BT-1,lo,hi); b=ev(D,BT,lo,hi)
      if a and b and a[0]>0: out['bt'].append(dict(D=D,BT=BT,lo=lo,hi=hi,a=a,b=b))
print('bt',len(out['bt']),flush=True)
for hi in (0.7,0.8,0.9):
  for D in range(18,61,3):
    for BT in range(10,91,10):
      for lo in [x/100 for x in range(15,51,5)]:
        a=ev(D,BT,lo,hi); b=ev(D,BT,round(lo-0.05,2),hi)
        if a and b and a[0]>0: out['gl'].append(dict(D=D,BT=BT,lo=lo,hi=hi,a=a,b=b))
print('gl',len(out['gl']),flush=True)
for D in range(18,61,3):
  for BT in range(10,91,5):
    r={g:ev(D,BT,*g) for g in [(0.3,0.7),(0.55,0.55),(0.7,0.7),(1.0,1.0)]}
    if all(r.values()) and r[(0.3,0.7)][0]>0: out['set'].append(dict(D=D,BT=BT,r={'%g/%g'%g:v for g,v in r.items()}))
print('set',len(out['set']),flush=True)
json.dump(out,open('risk_all.json','w'))
def summ(rows,lab):
    for mi,mn in ((2,'PLBX3'),(3,'LE1')):
        d=np.array([r['b'][mi]-r['a'][mi] for r in rows])*100
        if len(d)==0: continue
        print(f"  {lab:28s} {mn:5s} n={len(d):5d} riskier {int((d>0).sum()):5d}  median {np.median(d):+.3f}  IQR {np.percentile(d,25):+.3f}..{np.percentile(d,75):+.3f}  range {d.min():+.3f}..{d.max():+.3f}")
for kind in ('bt','gl'):
    rows=out[kind]; rev=[r for r in rows if r['b'][0]<r['a'][0]]; non=[r for r in rows if r['b'][0]>=r['a'][0]]
    print(kind.upper(),'pairs',len(rows),'reversed',len(rev))
    summ(rev,'reversed'); summ(non,'not reversed'); summ(rows,'all')
    for st in ('le60','60to180','gt180'):
        summ([r for r in rev if stratum(r['a'][0])==st],'reversed '+st); summ([r for r in rows if stratum(r['a'][0])==st],'all '+st)
print('SETTINGS (same dive), vs 30/70')
for g in ('0.55/0.55','0.7/0.7','1/1'):
    for mi,mn in ((2,'PLBX3'),(3,'LE1')):
        d=np.array([r['r'][g][mi]-r['r']['0.3/0.7'][mi] for r in out['set']])*100
        t=np.array([(r['r'][g][0]-r['r']['0.3/0.7'][0])/r['r']['0.3/0.7'][0] for r in out['set']])*100
        print(f"  {g:9s} {mn:5s} n={len(d)} dP median {np.median(d):+.3f} range {d.min():+.3f}..{d.max():+.3f}   stop time change median {np.median(t):+.1f}% range {t.min():+.1f}..{t.max():+.1f}%")
