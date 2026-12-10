import numpy as np, itertools
ht=np.array([5.0,8.0,12.5,18.5,27.0,38.3,54.3,77.0,109.0,146.0,187.0,239.0,305.0,390.0,498.0,635.0])
A=np.array([1.1696,1.0,0.8618,0.7562,0.62,0.5043,0.441,0.4,0.375,0.35,0.3295,0.3065,0.2835,0.261,0.248,0.2327])
B=np.array([0.5578,0.6514,0.7222,0.7825,0.8126,0.8434,0.8693,0.891,0.9092,0.9222,0.9319,0.9403,0.9477,0.9544,0.9602,0.9653])
k=np.log(2)/ht; W=0.0627; F=0.79
Pa=lambda z:1+z/10; q=lambda z:F*(Pa(z)-W)
def tol(z,gf): p=Pa(z); return p+gf*(A+p/B-p)
def hold(P,z,t): return q(z)+(P-q(z))*np.exp(-k*t)
def gfz(z,anc,lo,hi): return hi if anc==0 else hi+(lo-hi)*z/anc
def plan(D,BT,lo,hi,deep=0,h=0):
    P=np.full(16,q(0)); P=hold(P,D,BT)
    fs=0
    while not np.all(P<=tol(fs,lo)+0): fs+=3
    anc=fs+deep
    if anc>D: return None
    z=anc; stops=[]; tot=0
    if deep:
        if not np.all(P<=tol(anc,lo)): return None
        P=hold(P,z,h); tot+=h
    while z>0:
        nz=z-3; d=0
        while not np.all(P<=tol(nz,gfz(nz,anc,lo,hi))):
            P=hold(P,z,1); d+=1
            if d>500: return None
        stops.append(d+(h if (deep and z==anc) else 0)); tot+=d; z=nz
    return tot,fs,anc,stops
if __name__=="__main__":
  res=[]
  for D in range(18,61,3):
   for BT in range(10,61,5):
    for lo,hi in [(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7),(0.3,0.85),(0.5,0.8)]:
      s=plan(D,BT,lo,hi)
      if not s or s[0]==0: continue
      for deep in (3,6):
       for h in (0,1,2):
        d=plan(D,BT,lo,hi,deep,h)
        if d and d[0]+0<s[0] and h>0:
          res.append((len(s[3]),s[0]-d[0],D,BT,lo,hi,deep,h,s,d))
  res.sort(key=lambda r:(r[0],-r[1]))
  for r in res[:15]: print(r)
