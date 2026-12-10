import numpy as np, math
from trimix_fdown import aN,bN,aH,bH
HN=[5.0,8.0,12.5,18.5,27.0,38.3,54.3,77.0,109.0,146.0,187.0,239.0,305.0,390.0,498.0,635.0]
HH=[1.88,3.02,4.72,6.99,10.21,14.48,20.53,29.11,41.20,55.19,70.69,90.34,115.29,147.42,188.24,240.03]
HH[0]=1.51
def slack(i,pn,ph,Pa,g):
    P=pn+ph; a=(aN[i]*pn+aH[i]*ph)/P; b=(bN[i]*pn+bH[i]*ph)/P
    return Pa+g*(a+Pa/b-Pa)-P
rng=np.random.default_rng(5); worst=None; cnt=tot=0; single=0
for _ in range(300000):
    i=rng.integers(16); z=rng.uniform(3,60); Pa=1+z/10; g=rng.uniform(0.2,1.0)
    fhe=rng.uniform(0,0.8); fo2=rng.uniform(0.1,1-fhe); fn=1-fhe-fo2
    qn=fn*(Pa-0.0627); qh=fhe*(Pa-0.0627)
    if slack(i,qn+1e-12,qh,Pa,g)<0: continue          # equilibrium must be safe (HoldSafe)
    pn=rng.uniform(0,6); ph=rng.uniform(0,6)
    if pn+ph<1e-6 or slack(i,pn,ph,Pa,g)<0: continue
    tot+=1
    kn=math.log(2)/HN[i]; kh=math.log(2)/HH[i]
    for t in (0.5,1,2,5,10,20):
        n2=qn+(pn-qn)*math.exp(-kn*t); h2=qh+(ph-qh)*math.exp(-kh*t)
        s=slack(i,n2,h2,Pa,g)
        if s< -1e-9:
            cnt+=1; mixed=(pn-qn)*(ph-qh)<0
            if worst is None or s<worst[0]: worst=(s,i,round(z,1),round(g,2),round(fo2,2),round(fhe,2),round(pn,2),round(ph,2),t,mixed)
            break
print("feasible starts",tot,"hold violations",cnt,"worst",worst)
