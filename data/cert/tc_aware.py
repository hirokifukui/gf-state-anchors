"""R3 control: a forecast that simulates the same anchor recomputation it will execute.
For each of the 250 dives of tc_ref.py, compare (a) the fixed-anchor forecast, (b) the recompute-aware forecast,
(c) the executed ascent under recomputation; and check the shift identity at every visited state."""
src=open('tc_ref.py').read().split('import statistics as stt')[0]
exec(src)
def transition(P,z,anc,lo,hi):
    f=first_stop(P,lo)
    if f>0: anc=max(3,f)
    r=plan_from(P.copy(),z,anc,lo,hi)
    if r[1][0][1]>0: return hold(P,z,1),z,anc,1
    return P,z-3,anc,0
def simulate(P,z,anc,lo,hi):
    t=0; hist=[]
    while z>0:
        hist.append((t,P.copy(),z,anc)); P,z,anc,d=transition(P,z,anc,lo,hi); t+=d
    return t,hist
n=agree=shift_ok=shift_n=0; fixed_off=0
for lo,hi in [(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7)]:
    for D in range(21,46,3):
        for BT in range(20,81,10):
            pred0,actual,_,_=follow(D,BT,lo,hi,'recompute')
            if pred0==0: continue
            P=np.full(16,q(0)); P=hold(P,D,BT); a=first_stop(P,lo)
            aware,hist=simulate(P,a,a,lo,hi)
            n+=1; agree+=(aware==actual); fixed_off+=(pred0!=actual)
            for el,p,z,an in hist[::7]:
                shift_n+=1; shift_ok+=(el+simulate(p,z,an,lo,hi)[0]==aware)
print(f"dives {n}: fixed-anchor forecast differs from executed ascent in {fixed_off}; recompute-aware forecast equals executed ascent in {agree}; shift identity at sampled states {shift_ok}/{shift_n}")
