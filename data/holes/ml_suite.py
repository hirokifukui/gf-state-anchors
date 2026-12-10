"""Metamorphic tests on multi-segment profiles. Each case: list of (depth m, minutes)."""
import itertools, math, subprocess, sys, json
HT=[5.0,8.0,12.5,18.5,27.0,38.3,54.3,77.0,109.0,146.0,187.0,239.0,305.0,390.0,498.0,635.0]
K=[math.log(2)/h for h in HT]
def tissues(prof):
    x=[0.79*(1.0-0.0627)]*16; cur=0.0
    for d,t in prof:
        for _ in range(int(round(t*60))):
            if cur<d: cur=min(d,cur+0.3)
            elif cur>d: cur=max(d,cur-0.15)
            q=0.79*(1.0+cur/10-0.0627)
            x=[q+(xi-q)*math.exp(-k/60) for xi,k in zip(x,K)]
    return x,0.79*(1.0+cur/10-0.0627)
def cases(gfs):
    C=[]
    lv=[(36,10),(30,15),(30,25),(27,20),(24,30),(21,40),(40,12),(45,10)]
    sec=[(18,10),(15,20),(12,30),(18,25),(15,40),(12,15),(21,20)]
    for (gl,gh) in gfs:
      for (D1,t1),(D2,t2) in itertools.product(lv,sec):
        if D2>=D1: continue
        base=[(D1,t1),(D2,t2)]
        C.append(("deeper1",gl,gh,base,[(D1+3,t1),(D2,t2)]))
        C.append(("deeper2",gl,gh,base,[(D1,t1),(D2+3,t2)]))
        for m in (1,2,5):
            C.append(("longer2_%d"%m,gl,gh,base,[(D1,t1),(D2,t2+m)]))
        rb=[(D2,t2),(D1,t1)]
        C.append(("rev_deeper",gl,gh,rb,[(D2+3,t2),(D1,t1)]))
        C.append(("rev_longer1",gl,gh,rb,[(D2,t2+2),(D1,t1)]))
        for si in (30,60,120):
            r=[(D1,t1),(0,si),(D2+6,t2)]
            C.append(("rep_si",gl,gh,r,[(D1,t1),(0,si+30),(D2+6,t2)]))   # longer SI: expect not longer deco
            C.append(("rep_first_longer",gl,gh,r,[(D1,t1+3),(0,si),(D2+6,t2)]))
    return C
def run(driver, C):
    lines=[]
    for c in C:
        for p in (c[3],c[4]):
            lines.append(f"{c[1]} {c[2]} {len(p)} "+" ".join(f"{d} {t}" for d,t in p))
    out=subprocess.run(driver,input="\n".join(lines)+"\n",capture_output=True,text=True).stdout.split("\n")
    return out
if __name__=="__main__":
    drv=sys.argv[1:]; gfs=[(30,70),(55,70),(40,85),(20,80)]
    C=cases(gfs); out=run(drv,C)
    res=[]
    for k,c in enumerate(C):
        a=out[2*k].split(); b=out[2*k+1].split()
        res.append(dict(kind=c[0],gl=c[1],gh=c[2],base=c[3],alt=c[4],a=a,b=b))
    json.dump(res,open(sys.argv[0].replace(".py","")+"_"+drv[0].split("/")[-1]+".json","w"))
    print(len(C),"cases")
