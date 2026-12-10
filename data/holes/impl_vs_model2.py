import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import numpy as np, subprocess, math
HT=np.array([5.0,8.0,12.5,18.5,27.0,38.3,54.3,77.0,109.0,146.0,187.0,239.0,305.0,390.0,498.0,635.0])
A=np.array([1.1696,1.0,0.8618,0.7562,0.62,0.5043,0.441,0.4,0.375,0.35,0.3295,0.3065,0.2835,0.261,0.248,0.2327])
B=np.array([0.5578,0.6514,0.7222,0.7825,0.8126,0.8434,0.8693,0.891,0.9092,0.9222,0.9319,0.9403,0.9477,0.9544,0.9602,0.9653])
k=np.log(2)/HT
q=lambda z:0.79*(1+z/10-0.0627)
def flow(x,z,t): return q(z)+(x-q(z))*np.exp(-k*t)
def ramp(x,za,zb,t):
    qa,qb=q(za),q(zb); R=(qb-qa)/t
    return qa+R*(t-1/k)-(qa-x-R/k)*np.exp(-k*t)
def tol(z,g): p=1+z/10; return p+g*(A+p/B-p)
def ref(D,BT,lo,hi,anc):
    x=np.full(16,q(0)); dt=2/60
    # descent 18 m/min in 2-s steps, then bottom
    z=0.0; t=0.0
    while z<D-1e-9: nz=min(D,z+0.6); x=ramp(x,z,nz,dt); z=nz; t+=dt
    while t<BT-1e-9: x=flow(x,D,dt); t+=dt
    gf=lambda s: lo if s>=anc else hi+(lo-hi)*s/anc
    lvl=round(D*3); hold=0.0
    while lvl>0:
        s=3*((lvl-1)//9)   # stop governing the level we would move to
        y=ramp(x,lvl/3,(lvl-1)/3,dt)
        if np.all(y<=tol(s,gf(s))): x=y; lvl-=1
        else: x=flow(x,lvl/3,dt); hold+=dt
        if hold>500: return None
    return hold
def impl(drv,L):
    inp="\n".join(f"{lo} {hi} 1 {D} {BT}" for D,BT,lo,hi in L)+"\n"
    return subprocess.run([drv],input=inp,capture_output=True,text=True).stdout.split("\n")
L=[(D,BT,lo,hi) for D in range(18,49,6) for BT in range(10,61,10) for lo,hi in ((30,70),(55,70))]
for name,drv,ascale in (("hwOS",os.path.join(DRV,"hwos","hw_prof"),1.0),("OSTC4",os.path.join(DRV,"ostc4","o4_prof"),10.0),("Subsurface",os.path.join(DRV,"subsurface","ss_ml"),1.0)):
    out=impl(drv,L); diffs=[]
    for (D,BT,lo,hi),o in zip(L,out):
        f=o.split()
        if len(f)<5 or f[3]!="00": continue
        anc=float(f[2])*ascale; T=float(f[4])
        if anc<=0: anc=3.0
        r=ref(D,BT,lo/100,hi/100,anc)
        if r is None or (T==0 and r<0.05): continue
        diffs.append((T-r, r))
    d=np.array([a for a,_ in diffs]); r=np.array([b for _,b in diffs])
    print(f"{name}: n={len(d)} impl-model total stop min: mean {d.mean():+.2f} median {np.median(d):+.2f} min {d.min():+.2f} max {d.max():+.2f}",flush=True)
    m=r>=60
    if m.any(): print(f"   ref>=60 min (n={m.sum()}): relative diff median {100*np.median(d[m]/r[m]):+.1f}% range {100*(d[m]/r[m]).min():+.1f}..{100*(d[m]/r[m]).max():+.1f}%",flush=True)
