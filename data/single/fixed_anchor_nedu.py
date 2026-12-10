"""Two-point GF with a constant (state-independent) anchor on the NEDU 170 fsw/30 min profile.
gf(s) = hi + (lo-hi)*min(1, s/A).  Same planner as fraedrich.py."""
import numpy as np
import fraedrich as F
def plan_line(D,BT,lo,hi,A):
    g=lambda s: hi+(lo-hi)*min(1.0,s/A)
    x=np.full(16,F.q(0)); d=0.0; t=0
    while d<D: nd=min(D,d+1.0); x=F.step(x,d,nd); d=nd; t+=1
    while t<BT*60: x=F.step(x,D,D); t+=1
    stops=[]; s=int(np.ceil(D/10))*10
    while True:
        nxt=s-10 if s>10 else 0
        while d>s: nd=max(s,d-0.5); x=F.step(x,d,nd); d=nd
        if s<=0: break
        h=0
        while not F.ok(x,nxt,g(nxt)): x=F.step(x,s,s); h+=1
        if h>0: stops.append((s,h))
        s=nxt
    tdt=sum(h for _,h in stops)/60; first=next((s for s,h in stops if h>=60),None)
    return tdt,first,stops
print("NEDU 170/30. NEDU shallow schedule total stop time 174 min, first stop 40 fsw.")
for A in (70,100,170):
  for lo in (1.0,0.85,0.7):
    # bisection on hi for total stop time ~ 174
    a,b=0.2,lo
    for _ in range(18):
        m=(a+b)/2
        if plan_line(170,30,lo,m,A)[0]>174: a=m
        else: b=m
    t,f,st=plan_line(170,30,lo,b,A)
    print(f"A={A} fsw lo={lo:.2f} hi={b:.4f}: total stop time {t:.1f}, first significant stop {f} fsw, stops {[ (s,round(h/60,1)) for s,h in st]}")
for g in (0.5,):
    t,f,st=F.plan(170,30,g); print(f"single {g}: total stop time {t:.1f} first {f} stops {[(s,round(h/60,1)) for s,h in st]}")
