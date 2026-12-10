"""Example severity-keyed rule: key = deco time at GF 100 (computed at the start of the ascent),
GF = hi - (hi-lo)*min(1, key/tau), frozen for the ascent."""
import numpy as np
from fraedrich import plan, nst
LEVELS={"lenient":(0.95,0.70),"normal":(0.90,0.62),"strict":(0.85,0.55)}
k120=plan(120,28,1.0)[0]; k150=plan(150,21,1.0)[0]
tau=min(k120,k150)
print(f"key at 120 fsw/28 min = {k120:.1f} min, 150 fsw/21 min = {k150:.1f} min -> tau = {tau:.1f} min")
def gf(level,key): hi,lo=LEVELS[level]; return hi-(hi-lo)*min(1.0,key/tau)
def rule(D,BT,level):
    key=plan(D,BT,1.0)[0]; g=gf(level,key); t,f,_=plan(D,BT,g); return g,t,f,key
def ndl(D,level):
    lo,hi=0,400
    for _ in range(12):
        m=(lo+hi)//2
        if rule(D,m,level)[1]==0: lo=m
        else: hi=m
    return lo
print("\nNDL (min) at 40/60/80/100/130 fsw  [vs fixed 30/70 = GF 70 for no-stop]")
for lv in LEVELS: print(f"  {lv:8s}", [ndl(D,lv) for D in (40,60,80,100,130)])
print("  GF70    ", [nst(D,0.70) for D in (40,60,80,100,130)])
print("\nFraedrich tests")
for lv in LEVELS:
    g1,t1,f1,_=rule(170,30,lv); g2,t2,_,_=rule(120,50,lv); g3,t3,_,_=rule(150,40,lv)
    g4,_,_,_=rule(120,28,lv); g5,_,_,_=rule(150,21,lv)
    print(f"  {lv:8s} NEDU 170/30: GF {g1:.2f}, first significant stop {f1} fsw, stop time {t1:.1f} | 120/50 GF {g2:.2f} stop time {t2:.1f} | 150/40 GF {g3:.2f} stop time {t3:.1f} | GF at 120/28 {g4:.2f}, 150/21 {g5:.2f}")
print("\nMonotonicity in bottom time and continuity at the NDL (deco min, 60 and 100 fsw)")
for lv in LEVELS:
    for D in (60,100):
        seq=[rule(D,bt,lv)[1] for bt in range(5,81)]
        dips=sum(1 for a,b in zip(seq,seq[1:]) if b<a-1e-9)
        first=next((round(x,1) for x in seq if x>0),None)
        mx_jump=max(b-a for a,b in zip(seq,seq[1:]))
        print(f"  {lv:8s} {D} fsw: dips {dips}, first nonzero deco {first} min, largest 1-min increase {mx_jump:.1f} min")
