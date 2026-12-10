"""C2 check: after path normalization, recompute GF_low pairs with |dP| < 1e-2 pp at dt = 0.025 min and count class changes
(class: up / down / tie at 1e-4 pp)."""
import sys, json, numpy as np
sys.path.insert(0,'../cert'); import model as M
from pdcs import profile
from pdcs_fast import risk
A=json.load(open('risk_all.json'))
cls=lambda d: 'tie' if abs(d)<=1e-4 else ('up' if d>0 else 'down')
def P(D,BT,lo,hi,m,dt):
    s=M.plan(D,BT,lo,hi); return risk(profile(D,BT,s[3],s[2]),m,dt=dt)
for mi,m in ((3,'LE1'),(2,'PLBX3')):
    near=[r for r in A['gl'] if abs(100*(r['b'][mi]-r['a'][mi]))<1e-2]
    ch=0
    for r in near:
        d1=100*(r['b'][mi]-r['a'][mi])
        d2=100*(P(r['D'],r['BT'],round(r['lo']-0.05,2),r['hi'],m,0.025)-P(r['D'],r['BT'],r['lo'],r['hi'],m,0.025))
        ch+= cls(d1)!=cls(d2)
    print(m,'pairs with |dP|<0.01 pp:',len(near),'class changes at dt=0.025:',ch)
