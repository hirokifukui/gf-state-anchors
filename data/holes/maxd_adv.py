import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import sys; sys.path.insert(0,os.path.join(DATA,'cert'))
import numpy as np
from model import *
def gfa(z,anc,lo,hi): return lo if z>=anc else hi+(lo-hi)*z/anc
def plan_c(D,BT,lo,hi,anc):
    P=np.full(16,q(0)); P=hold(P,D,BT); z=0
    while not np.all(P<=tol(z,gfa(z,anc,lo,hi))): z+=3
    tot=0.0
    while z>0:
        nz=z-3
        if np.all(P<=tol(nz,gfa(nz,anc,lo,hi))): z=nz; continue
        a,b=0.0,1.0
        while not np.all(hold(P,z,b)<=tol(nz,gfa(nz,anc,lo,hi))): b*=2
        for _ in range(36):
            m=(a+b)/2
            if np.all(hold(P,z,m)<=tol(nz,gfa(nz,anc,lo,hi))): b=m
            else: a=m
        P=hold(P,z,b); tot+=b; z=nz
    return tot
rule=sys.argv[1]; seed=int(sys.argv[2]); N=int(sys.argv[3])
rng=np.random.default_rng(seed); worst=(0,); n=v=0
for _ in range(N):
    D=rng.uniform(9,100); BT=rng.uniform(1,120); lo=rng.uniform(0.02,0.7); hi=rng.uniform(lo+0.05,1.0)
    dd=rng.choice([0.1,0.5,1.0,3.0])
    f=(lambda d: d) if rule=='maxdepth' else (lambda d: d/2)
    a=plan_c(D,BT,lo,hi,f(D)); b=plan_c(D+dd,BT,lo,hi,f(D+dd))
    if a<=0: continue
    n+=1
    if b<a-1e-6: v+=1; worst=max(worst,(a-b,D,dd,BT,lo,hi))
print(rule,seed,"pairs",n,"viol",v,worst,flush=True)
