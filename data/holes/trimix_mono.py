import itertools
from trimix_real import expose, slack_all
def plan(bf,D,BT,gl,gh,sw,anc):
    bf_o,bf_h=bf; fn=1-bf_o-bf_h
    pn=[0.79*(1-0.0627)]*16; ph=[0.0]*16; z=0.0
    while z<D: z=min(D,z+3); pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    for _ in range(int(round(BT*6))): pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    gas=lambda s:((0.0,0.0) if s<=6 else (sw[1],0.0) if s<=sw[0] else (fn,bf_h))
    gfz=lambda s: gl if s>=anc else gh+(gl-gh)*s/anc
    s=3*int(D//3); t=0.0
    if s<D: pn,ph=expose(pn,ph,s,*gas(s),(D-s)/9)
    while s>0:
        ns=s-3
        while True:
            a,b=expose(pn,ph,ns,*gas(ns),3/9)   # trial ascent to next stop
            if slack_all(a,b,1+ns/10,gfz(ns))>=0: pn,ph=a,b; break
            pn,ph=expose(pn,ph,s,*gas(s),1/6); t+=1/6
            if t>600: return None
        s=ns
    return t
v=n=0; ex=None
for bf,D,(gl,gh),sw,anc in itertools.product([(0.18,0.45),(0.10,0.70),(0.21,0.35)],[45,60,75],[(0.3,0.7),(0.5,0.8)],[(21,0.5)],[21,30]):
    prev=None
    for BT in range(5,41):
        t=plan(bf,D,BT,gl,gh,sw,anc)
        if prev is not None and t is not None:
            n+=1
            if t<prev-1e-9: v+=1; ex=max(ex or (0,),(prev-t,bf,D,BT,gl,gh,anc))
        prev=t
print("trimix+switch fixed anchor BT pairs",n,"violations",v,ex)
