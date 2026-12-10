import math, itertools
from trimix_fdown import aN,bN,aH,bH
from trimix_stay import HN,HH
kN=[math.log(2)/h for h in HN]; kH=[math.log(2)/h for h in HH]
def slack_all(pn,ph,Pa,g):
    s=1e9
    for i in range(16):
        P=pn[i]+ph[i]; a=(aN[i]*pn[i]+aH[i]*ph[i])/P; b=(bN[i]*pn[i]+bH[i]*ph[i])/P
        s=min(s,Pa+g*(a+Pa/b-Pa)-P)
    return s
def expose(pn,ph,z,fn,fh,t):
    Pa=1+z/10-0.0627
    return ([fn*Pa+(x-fn*Pa)*math.exp(-k*t) for x,k in zip(pn,kN)],[fh*Pa+(x-fh*Pa)*math.exp(-k*t) for x,k in zip(ph,kH)])
found=0; checked=0; ex=None
for (tz,tf),(bf_o,bf_h),D,BT,(gl,gh) in itertools.product([(12,0.68),(21,0.68),(30,0.79)],[(0.18,0.45),(0.15,0.55),(0.10,0.70),(0.21,0.35)],[45,60,75,90],[10,20,30],[(0.3,0.7),(0.5,0.8),(0.2,0.85)]):
    pn=[0.79*(1-0.0627)]*16; ph=[0.0]*16
    # descend on travel gas to tz (at 18 m/min in 10 s steps), switch, descend to D, bottom
    z=0.0
    while z<tz: z=min(tz,z+3); pn,ph=expose(pn,ph,z,tf,0.0,1/6)
    fn=1-bf_o-bf_h
    while z<D: z=min(D,z+3); pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    for _ in range(int(BT*6)): pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    # ascend on bottom gas: at each 3 m level, test whether a 1-min hold breaks a ceiling that held before
    anc=D
    for s in range(int(D//3)*3,0,-3):
        g=gl if s>=anc else gh+(gl-gh)*s/anc
        pn,ph=expose(pn,ph,s,fn,bf_h,0.3)
        before=slack_all(pn,ph,1+s/10,g)
        if before<0: continue
        checked+=1
        p2,h2=expose(pn,ph,s,fn,bf_h,1.0)
        after=slack_all(p2,h2,1+s/10,g)
        if after<-1e-9:
            found+=1
            if ex is None or after<ex[0]: ex=(after,tz,tf,bf_o,bf_h,D,BT,gl,gh,s)
print("checked holds",checked,"ceiling broken by holding",found,ex)
