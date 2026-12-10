"""Severity-keyed rule vs GF 70 and GF 100 (fsw planner of fraedrich.py), PLBX3 and LE1 (pdcs_fast, 33 fsw/atm).
Regions: key = 0 (no-stop at GF 100), 0 < key < tau, key >= tau."""
import sys; sys.path.insert(0,'../single')
import json, numpy as np
import fraedrich as F
from pdcs_fast import risk
LEVELS={'lenient':(0.95,0.70),'normal':(0.90,0.62),'strict':(0.85,0.55)}
TAU=min(F.plan(120,28,1.0)[0],F.plan(150,21,1.0)[0])
def sevgf(lv,key): hi,lo=LEVELS[lv]; return hi-(hi-lo)*min(1.0,key/TAU)
def segs(D,BT,st,asc=30,desc=60):
    S=[(0,D,D/desc),(D,D,BT-D/desc)]; z=D
    for s,h in st: S.append((z,s,(z-s)/asc)); z=s; S.append((z,z,h/60))
    S.append((z,0,z/asc)); return S
def P(D,BT,g):
    t,f,st=F.plan(D,BT,g); sg=segs(D,BT,st)
    return t,risk(sg,'PLBX3',dt=0.1,units='fsw'),risk(sg,'LE1',dt=0.1,units='fsw')
rows=[]
for D in (40,60,80,100,130):
  for BT in range(5,121,5):
    key=F.plan(D,BT,1.0)[0]; r=dict(D=D,BT=BT,key=key)
    for lv in LEVELS: r[lv]=P(D,BT,sevgf(lv,key))
    r['gf70']=P(D,BT,0.7); r['gf100']=P(D,BT,1.0); rows.append(r)
json.dump(rows,open('sev_risk2.json','w'))
print('tau',round(TAU,2))
for reg,cond in (('key=0',lambda k:k==0),('0<key<tau',lambda k:0<k<TAU),('key>=tau',lambda k:k>=TAU)):
    sub=[r for r in rows if cond(r['key'])]
    print(reg,'n',len(sub),'P(GF70) range PLBX3 %.2f-%.2f LE1 %.2f-%.2f'%(100*min(r['gf70'][1] for r in sub),100*max(r['gf70'][1] for r in sub),100*min(r['gf70'][2] for r in sub),100*max(r['gf70'][2] for r in sub)))
    for lv in ('lenient','normal','strict','gf100'):
        for mi,mn in ((1,'PLBX3'),(2,'LE1')):
            d=[100*(r[lv][mi]-r['gf70'][mi]) for r in sub]
            print(f"   {lv:8s} {mn:5s} vs GF70: {min(d):+.3f}..{max(d):+.3f}")
