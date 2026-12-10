"""§4 time consistency of OSTC4 and hwOS: columns D BT GFlo GFhi predicted_runtime actual_runtime ...;
dives whose first predicted time from leaving the bottom to the surface is 0 < pred-BT <= 120 min."""
import numpy as np, sys
for f in ('ostc4_timeconsistency.txt','hwos_timeconsistency.txt'):
    A=np.array([list(map(float,l.split())) for l in open(sys.argv[1]+'/'+f) if l.strip()])
    BT,pred,act=A[:,1],A[:,4],A[:,5]; m=((pred-BT)>0)&((pred-BT)<=120)
    print(f,'n',int(m.sum()),'median actual-predicted %.3f min'%np.median(act[m]-pred[m]))
