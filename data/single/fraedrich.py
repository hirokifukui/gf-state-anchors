"""Single-GF ZHL-16C (1b) planner, depths in fsw, pressures in bar throughout (33 fsw = 1 atm = 1.01325 bar,
surface 1.01325 bar, water vapour 0.0627 bar, a coefficients in bar),
NEDU-style: descent 60 fsw/min, ascent 30 fsw/min, stops every 10 fsw, last stop 10 fsw,
whole-second integration, a stop is 'significant' if it lasts >= 1 min."""
import numpy as np, sys
HT=np.array([5.0,8.0,12.5,18.5,27.0,38.3,54.3,77.0,109.0,146.0,187.0,239.0,305.0,390.0,498.0,635.0])
A=np.array([1.1696,1.0,0.8618,0.7562,0.62,0.5043,0.441,0.4,0.375,0.35,0.3295,0.3065,0.2835,0.261,0.248,0.2327])
B=np.array([0.5578,0.6514,0.7222,0.7825,0.8126,0.8434,0.8693,0.891,0.9092,0.9222,0.9319,0.9403,0.9477,0.9544,0.9602,0.9653])
k=np.log(2)/HT/60.0  # per second
ATM=1.01325
Pa=lambda d:ATM*(1+d/33.0)
q=lambda d:0.79*(Pa(d)-0.0627)
def step(x,d0,d1,dt=1.0):
    qa,qb=q(d0),q(d1)
    if qa==qb: return qa+(x-qa)*np.exp(-k*dt)
    R=(qb-qa)/dt
    return qa+R*(dt-1/k)-(qa-x-R/k)*np.exp(-k*dt)
def ok(x,d,g): p=Pa(d); return np.all(x<=p+g*(A+p/B-p))
def plan(D,BT,g,desc=60,asc=30,last=10):
    x=np.full(16,q(0)); d=0.0; t=0
    while d<D: nd=min(D,d+desc/60); x=step(x,d,nd); d=nd; t+=1
    while t<BT*60: x=step(x,D,D); t+=1
    stops=[]; 
    # ascend; at each 10-fsw stop depth, hold until the next stop's ceiling is clear
    s=int(np.ceil(D/10))*10
    while True:
        nxt=s-10 if s>last else 0
        # move up from d toward s if d>s
        while d>s: nd=max(s,d-asc/60); x=step(x,d,nd); d=nd
        if s<=0: break
        # hold at s until nxt is safe (check state as at arrival: ascent time small; use current state)
        h=0
        while not ok(x,nxt,g): x=step(x,s,s); h+=1
        if h>0: stops.append((s,h))
        s=nxt
    tdt=sum(h for _,h in stops)/60
    first=next((s for s,h in stops if h>=60),None)
    return tdt,first,stops
def nst(D,g):
    lo,hi=0,400
    for _ in range(12):
        m=(lo+hi)//2
        if plan(D,m,g)[0]==0: lo=m
        else: hi=m
    return lo
if __name__=="__main__":
    print("GF  | NEDU 170/30: first significant stop, stop time, stop+travel | 120/50 stop, +travel | 150/40 stop, +travel | NST 60/80/100/130 fsw")
    for g in (1.0,0.9,0.8,0.75,0.7,0.65,0.6,0.55,0.5,0.45):
        t1,f1,_=plan(170,30,g); a=plan(120,50,g)[0]; b=plan(150,40,g)[0]
        ns=[nst(D,g) for D in (60,80,100,130)]
        print(f"{g:.2f} | {f1} fsw, {t1:.1f}, {t1+170/30:.1f} | {a:.1f}, {a+4:.1f} | {b:.1f}, {b+5:.1f} | {ns}",flush=True)
