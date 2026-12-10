import numpy as np
aN=[1.2599,1.0000,0.8618,0.7562,0.6200,0.5043,0.4410,0.4000,0.3750,0.3500,0.3295,0.3065,0.2835,0.2610,0.2480,0.2327]
bN=[0.5050,0.6514,0.7222,0.7825,0.8126,0.8434,0.8693,0.8910,0.9092,0.9222,0.9319,0.9403,0.9477,0.9544,0.9602,0.9653]
aH=[1.7424,1.3830,1.1919,1.0458,0.9220,0.8205,0.7305,0.6502,0.5950,0.5545,0.5333,0.5189,0.5181,0.5176,0.5172,0.5119]
bH=[0.4245,0.5747,0.6527,0.7223,0.7582,0.7957,0.8279,0.8553,0.8757,0.8903,0.8997,0.9073,0.9122,0.9171,0.9217,0.9267]
def slack(i,pn,ph,Pamb,g):
    P=pn+ph; a=(aN[i]*pn+aH[i]*ph)/P; b=(bN[i]*pn+bH[i]*ph)/P
    return Pamb+g*(a+Pamb/b-Pamb)-P
rng=np.random.default_rng(1); best=None; cnt=0; tot=0
for _ in range(400000):
    i=rng.integers(16); Pamb=rng.uniform(1.0,7.0); g=rng.uniform(0.1,1.0)
    pn=rng.uniform(0.05,6); ph=rng.uniform(0,6)
    if slack(i,pn,ph,Pamb,g)<0: continue
    tot+=1
    # lower one component
    for which in (0,1):
        d=rng.uniform(0,1)*(pn if which==0 else ph)
        pn2,ph2=(pn-d,ph) if which==0 else (pn,ph-d)
        if pn2+ph2<=1e-9: continue
        s2=slack(i,pn2,ph2,Pamb,g)
        if s2< -1e-12:
            cnt+=1
            if best is None or s2<best[0]: best=(s2,i,Pamb,g,pn,ph,pn2,ph2)
print("feasible samples",tot,"violations",cnt); print("worst",best)
