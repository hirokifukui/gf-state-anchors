import numpy as np
from trimix_fdown import aN,bN,aH,bH
def f(i,pn,ph,Pa,g):
    P=pn+ph; return Pa+g*((aN[i]*pn+aH[i]*ph)/P + Pa*P/(bN[i]*pn+bH[i]*ph) - Pa) - P
worst=(0,None); n=0
for i in range(16):
  for Pa in np.linspace(0.6,15,60):
    for g in np.linspace(0.05,1.0,40):
      for r in np.linspace(0,1,101):     # He fraction of inert
        # find boundary P where f=0 along ray
        lo,hi=1e-6,200.0
        fl=lambda P: f(i,P*(1-r)+1e-15,P*r,Pa,g)
        if fl(hi)>0: continue
        for _ in range(80):
            m=(lo+hi)/2
            if fl(m)>=0: lo=m
            else: hi=m
        P=lo; pn,ph=P*(1-r),P*r; h=1e-7
        for dn,dh in ((h,0),(0,h)):
            if (dn and pn<2*h) or (dh and ph<2*h): continue
            d=(f(i,pn-dn,ph-dh,Pa,g)-f(i,pn,ph,Pa,g))/h  # change when lowering
            n+=1
            if d<worst[0]: worst=(d,(i,round(Pa,2),round(g,3),r,P))
print("boundary checks",n,"most negative gain on lowering",worst)
