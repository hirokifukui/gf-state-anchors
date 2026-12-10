"""Numba version of pdcs.risk (same equations, same conventions: arterial N2 = 0.79*(P-0.0619) atm,
continuous LE1 linear branch). Checked against pdcs.risk and against Murphy et al. 2018 Table 5 (le1_check.out)."""
import numpy as np
from numba import njit
import pdcs
PFVG=0.1917
def _m(name):
    m=pdcs.MODELS[name]; return m['g'],m['k'],np.where(np.isinf(m['pxo']),1e9,m['pxo']),m['thr']
@njit(cache=True)
def _risk(z0s,z1s,Ts,g,k,pxo,thr,dt,scale,off,fn2,ph2o):
    P=off; a=fn2*(P-ph2o)
    p=np.full(3,a); R=np.zeros(3)
    for s in range(z0s.shape[0]):
        T=Ts[s]
        n=max(1,int(round(T/dt))); h=T/n
        for i in range(n):
            z=z0s[s]+(z1s[s]-z0s[s])*(i+0.5)/n
            P=off+z*scale; a=fn2*(P-ph2o)
            for c in range(3):
                ss=p[c]+PFVG-P
                if ss>pxo[c]: dp=k[c]*(a-(P+pxo[c]-PFVG))
                else: dp=k[c]*(a-p[c])
                r=(ss-thr[c])/P
                if r>0: R[c]+=r*h
                p[c]+=dp*h
    return 1.0-np.exp(-(g*R).sum())
def risk(segs,model='PLBX3',dt=0.05,after=48*60,units='m'):
    g,k,pxo,thr=_m(model)
    S=list(segs)+[(0,0,after)]
    z0=np.array([s[0] for s in S],float); z1=np.array([s[1] for s in S],float); T=np.array([s[2] for s in S],float)
    if units=='m': scale,off=0.1/1.01325,1/1.01325
    else: scale,off=1/33.0,1.0
    return _risk(z0,z1,T,g,k,pxo,thr,dt,scale,off,0.79,0.0619)
if __name__=="__main__":
    import time
    for D,BT in [(18,60),(30,25),(40,10)]:
        segs=pdcs.profile(D,BT,[],0)
        for m in ('PLBX3','LE1'):
            t=time.time(); a=risk(segs,m,dt=0.1); t1=time.time()-t
            b=pdcs.risk(segs,m,'h2o',dt=0.1)
            print(D,BT,m,round(100*a,4),round(100*b,4),'%.3fs'%t1)
