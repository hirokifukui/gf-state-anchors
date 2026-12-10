"""Reproduce Murphy et al. (2017) Table 5: 2.3% iso-risk air no-stop limits, LE1 (Wm=0), descent 75 fsw/min
(excluded from bottom time), ascent 30 fsw/min. Variants: arterial N2 convention and sign of PFVG in the linear rate."""
import numpy as np, itertools
PFVG=0.1917
g=np.array([3.69e-3,8.27e-5,1.12e-3]); k=np.array([6.51e-1,1.78e-2,1.92e-3]); pxo=np.array([np.inf,5.57e-2,np.inf]); thr=np.array([0,0,1.13e-1])
TARGET={30:265,40:160,50:105,60:73,80:42,100:28,130:18,160:13,190:9}
def risk(D,BT,var,sgn,fsw=33.0,dt=0.05,after=24*60):
    pf=lambda d:1+d/fsw
    part=lambda P:0.79*{'h2o':P-0.0619,'dry':P,'pfvg':P-PFVG}[var]
    p=np.full(3,part(1.0)); R=np.zeros(3)
    segs=[(0,D,D/75),(D,D,BT),(D,0,D/30),(0,0,after)]
    for z0,z1,T in segs:
        n=max(1,int(round(T/dt))); h=T/n
        for i in range(n):
            z=z0+(z1-z0)*(i+0.5)/n; P=pf(z); a=part(P)
            lin=(p+PFVG-P)>pxo
            dp=np.where(lin,k*(a-(P+pxo-sgn*PFVG)),k*(a-p))
            R+=np.maximum(0,(p+PFVG-P-thr)/P)*h; p=p+dp*h
    return 1-np.exp(-(g*R).sum())
def ndl(D,var,sgn,P=0.023):
    lo,hi=0.0,600.0
    for _ in range(16):
        m=(lo+hi)/2
        if risk(D,m,var,sgn,dt=0.1)<P: lo=m
        else: hi=m
    return lo
for var,sgn in itertools.product(('h2o','dry','pfvg'),(1,-1)):
    res={D:round(ndl(D,var,sgn),1) for D in TARGET}
    err=[res[D]-TARGET[D] for D in TARGET]
    print(var,'PFVG sign in linear rate',('+' if sgn>0 else '-'),res,'max|err| %.1f'%max(abs(e) for e in err),flush=True)
