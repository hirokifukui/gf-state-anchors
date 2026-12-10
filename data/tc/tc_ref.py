from model import *
def first_stop(P,lo):
    fs=0
    while not np.all(P<=tol(fs,lo)): fs+=3
    return fs
def plan_from(P,z,anc,lo,hi):
    """greedy from current stop depth z (grid), anchor anc fixed; returns stop list and total"""
    tot=0; stops=[]
    while z>0:
        nz=z-3; d=0
        while not np.all(P<=tol(nz,gfz(nz,anc,lo,hi))):
            P=hold(P,z,1); d+=1
            if d>3000: return None
        stops.append((z,d)); tot+=d; z=nz
    return tot,stops
def follow(D,BT,lo,hi,rule):
    P=np.full(16,q(0)); P=hold(P,D,BT)
    fs=first_stop(P,lo); anc=fs; z=fs; t=0
    pred0=plan_from(P,z,anc,lo,hi)[0]; drift_up=0; drift_dn=0
    while z>0:
        if rule=='recompute': anc=max(3,first_stop(P,lo)) if first_stop(P,lo)>0 else anc
        if rule=='ratchet': anc=max(anc,first_stop(P,lo))
        r=plan_from(P,z,anc,lo,hi)
        pred=t+r[0]; drift_up=max(drift_up,pred-pred0); drift_dn=max(drift_dn,pred0-pred)
        d=r[1][0][1]
        if d>0: P=hold(P,z,1); t+=1
        else: z-=3
    return pred0,t,drift_up,drift_dn
import statistics as stt
for rule in ('frozen','ratchet','recompute'):
    ups=[];n=0;inc=0
    for lo,hi in [(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7)]:
        for D in range(21,46,3):
            for BT in range(20,81,10):
                r=follow(D,BT,lo,hi,rule)
                if r[0]==0: continue
                n+=1; ups.append(r[1]-r[0]); inc+= abs(r[1]-r[0])>0 or r[2]>0 or r[3]>0
    print(rule,"n",n,"inconsistent",inc,"actual-pred0 median %.1f max %.1f"%(stt.median(ups),max(ups)))
