"""Probabilistic DCS risk, PLBX3 (EE1, no threshold) and LE1, parameters from
Murphy FG (2017) Duke dissertation, Table 5 (BIG292, marginal DCS weighted 0).
Pressures in atm, rates and gains in min^-1.  PFVG = 0.1917 atm.
Risk r_i = max(0, (p_i + PFVG - Pamb - thr_i)/Pamb); P = 1 - exp(-sum g_i int r_i dt).
Arterial N2 = FN2*(Pamb-0.0619) ('h2o', validated against Murphy et al. 2018 Table 5 LE1 NDLs within 1.3 min, see le1_check.out); 'dry' and 'pfvg' kept only as failed alternatives."""
import numpy as np
PFVG=0.1917; FN2=0.79; BAR2ATM=1/1.01325
MODELS={
 'PLBX3':dict(g=np.array([3.06e-3,4.82e-4,2.46e-4]),k=np.array([5.58e-1,4.48e-3,2.03e-3]),
              pxo=np.array([np.inf,np.inf,np.inf]),thr=np.zeros(3)),
 'LE1':  dict(g=np.array([3.69e-3,8.27e-5,1.12e-3]),k=np.array([6.51e-1,1.78e-2,1.92e-3]),
              pxo=np.array([np.inf,5.57e-2,np.inf]),thr=np.array([0,0,1.13e-1])),
}
def pamb(z): return (1+z/10.0)*BAR2ATM
def part(z,var,fn2=FN2,pf=None):
    P=(pf or pamb)(z)
    return fn2*{'h2o':P-0.0619,'dry':P,'pfvg':P-PFVG}[var]
def risk(segs,model='PLBX3',var='h2o',dt=0.05,after=48*60,fn2=FN2,pf=None):
    """segs: list of (z_start,z_end,minutes) linear segments; then surface for `after` min."""
    m=MODELS[model]; g,k,pxo,thr=m['g'],m['k'],m['pxo'],m['thr']
    pf=pf or pamb
    p=np.full(3,part(0,var,fn2,pf)); R=np.zeros(3)
    def step(z,h):
        nonlocal p,R
        P=pf(z); a=part(z,var,fn2,pf)
        lin=(p+PFVG-P)>pxo
        dp=np.where(lin,k*(a-(P+pxo-PFVG)),k*(a-p))
        R+=np.maximum(0,(p+PFVG-P-thr)/P)*h
        p=p+dp*h
    for z0,z1,T in list(segs)+[(0,0,after)]:
        n=max(1,int(round(T/dt))); h=T/n
        for i in range(n): step(z0+(z1-z0)*(i+0.5)/n,h)
    return 1-np.exp(-(g*R).sum())
def profile(D,BT,stops,anc=None,vasc=9.0,vdesc=18.0):
    """stops: list of minutes at anc, anc-3, ..., 3 (model.py order). Planner travel is instantaneous;
    for risk we replay with descent within BT and ascent at vasc between stops."""
    segs=[]
    td=D/vdesc
    segs.append((0,D,td)); segs.append((D,D,max(0,BT-td)))
    z=D
    depths=[anc-3*i for i in range(len(stops))] if stops else []
    for zs,t in zip(depths,stops):
        segs.append((z,zs,(z-zs)/vasc)); z=zs
        if t>0: segs.append((z,z,t))
    segs.append((z,0,z/vasc))
    return normalize(segs)
def normalize(segs):
    """Path normalisation: drop zero-length segments and merge consecutive travel segments that continue at the same rate,
    so that the same physical path (e.g. with or without zero-minute stops) gives the same integration grid."""
    out=[]
    for z0,z1,T in segs:
        if T<=0: continue
        if out:
            a0,a1,aT=out[-1]
            if a1==z0 and a0!=a1 and z0!=z1 and abs((a1-a0)/aT-(z1-z0)/T)<1e-12:
                out[-1]=(a0,z1,aT+T); continue
        out.append((z0,z1,T))
    return out
if __name__=="__main__":
    # sanity: USN-like no-stop dives
    for D,BT in [(18,60),(30,25),(40,10),(12,200)]:
        print(D,BT,[round(100*risk(profile(D,BT,[],0),m,v),2) for m in MODELS for v in ('h2o','dry','pfvg')])
