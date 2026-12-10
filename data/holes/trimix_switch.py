import itertools
from trimix_real import expose, slack_all
found=checked=0; ex=None
for (bf_o,bf_h),D,BT,(gl,gh),sw in itertools.product([(0.18,0.45),(0.15,0.55),(0.10,0.70),(0.21,0.35)],[45,60,75,90],[10,20,30],[(0.3,0.7),(0.5,0.8),(0.2,0.85)],[(21,0.5),(36,0.68),(21,0.68)]):
    pn=[0.79*(1-0.0627)]*16; ph=[0.0]*16; fn=1-bf_o-bf_h; z=0.0
    while z<D: z=min(D,z+3); pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    for _ in range(int(BT*6)): pn,ph=expose(pn,ph,z,fn,bf_h,1/6)
    anc=D
    for s in range(int(D//3)*3,0,-3):
        g=gl if s>=anc else gh+(gl-gh)*s/anc
        gn,gh_=(sw[1],0.0) if s<=sw[0] else (fn,bf_h)
        if s<=6: gn,gh_=(0.0,0.0)
        pn,ph=expose(pn,ph,s,gn,gh_,0.3)
        if slack_all(pn,ph,1+s/10,g)<0: continue
        checked+=1
        for t in (0.25,0.5,1,2,4):
            p2,h2=expose(pn,ph,s,gn,gh_,t)
            a=slack_all(p2,h2,1+s/10,g)
            if a<-1e-9:
                found+=1
                if ex is None or a<ex[0]: ex=(a,bf_o,bf_h,D,BT,gl,gh,sw,s,t)
                break
print("checked holds",checked,"ceiling broken by holding after a switch",found,ex)
