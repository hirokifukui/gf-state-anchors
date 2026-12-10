"""Fixed-anchor counterfactual for the 32 reversed bottom-time pairs.
Anchor A fixed at the lighter dive's anchor; GF = GF_low at and below A, linear to GF_high at the surface.
The first stop is the shallowest 3 m level s with the heavy tissue within tol(s, gf(s)) (it may be deeper than A),
and every later move is checked against the same GF function. Reference planner of cert/model.py."""
import sys, json, numpy as np
sys.path.insert(0,'../cert'); import model as M
from pdcs import profile
from pdcs_fast import risk
TOL=1e-4  # percentage points: differences below this count as ties
rows=[r for r in json.load(open('pairs.json')) if r['kind']=='bt']
out=[]
for r in rows:
    D,BT,lo,hi=r['D'],r['BT'],r['lo'],r['hi']; A=r['light']['anc']
    gf=lambda z: hi+(lo-hi)*min(z/A,1.0) if A>0 else hi
    x=M.hold(np.full(16,M.q(0)),D,BT)
    s=0
    while not np.all(x<=M.tol(s,gf(s))): s+=3
    assert s<=D
    z=s; stops=[]
    while z>0:
        nz=z-3; t=0
        while not np.all(x<=M.tol(nz,gf(nz))): x=M.hold(x,z,1); t+=1
        assert np.all(x<=M.tol(nz,gf(nz)))
        stops.append(t); z=nz
    rk={m:(risk(profile(D,BT,r['heavy']['stops'],r['heavy']['anc']),m,dt=0.1),risk(profile(D,BT,stops,s),m,dt=0.1)) for m in ('PLBX3','LE1')}
    out.append(dict(D=D,BT=BT,lo=lo,hi=hi,A=A,first=s,tot_fix=sum(stops),tot_own=r['heavy']['tot'],tot_light=r['light']['tot'],r=rk))
json.dump(out,open('pairs_fix2.json','w'),indent=1)
print('first stop deeper than fixed anchor in',sum(o['first']>o['A'] for o in out),'of',len(out))
print('stop time: own vs fixed-anchor control: own shorter in',sum(o['tot_own']<o['tot_fix'] for o in out))
for m in ('PLBX3','LE1'):
    d=np.array([100*(o['r'][m][0]-o['r'][m][1]) for o in out])
    print(m,'own riskier',int((d>TOL).sum()),'ties',int((abs(d)<=TOL).sum()),'of',len(d),'median %+.3f range %+.3f..%+.3f'%(np.median(d),d.min(),d.max()))
