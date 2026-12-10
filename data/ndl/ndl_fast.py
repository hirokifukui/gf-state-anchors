import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import subprocess, sys, json
DRV={"hwOS":os.path.join(DRV,"hwos","hw_prof"),"OSTC4":os.path.join(DRV,"ostc4","o4_prof"),"Subsurface":os.path.join(DRV,"subsurface","ss_ml")}
name=sys.argv[1]; drv=DRV[name]
def one(line):
    f=subprocess.run([drv],input=line+"\n",capture_output=True,text=True).stdout.split()
    return (float(f[4]),float(f[5])) if len(f)>=6 and f[3]=="00" else None
def first_deco(make,lo,hi):
    # smallest t in (lo,hi] with stops>0, assuming monotone-ish in t (verified by neighbours)
    if not (one(make(hi)) or (0,0))[0]>0: return None
    while hi-lo>1:
        m=(lo+hi)//2
        r=one(make(m))
        if r and r[0]>0: hi=m
        else: lo=m
    return hi
GFS=[(30,70),(70,70),(40,85),(85,85)]
res={"square":[],"multilevel":[]}
for gl,gh in GFS:
    for D in (15,18,21,24,27,30,33,36,39):
        mk=lambda t:f"{gl} {gh} 1 {D} {t}"
        t=first_deco(mk,0,240)
        if t is None: continue
        res["square"].append(dict(gl=gl,gh=gh,D=D,ndl=t-1,after=[one(mk(t)),one(mk(t+1)),one(mk(t+4))]))
    for D1 in (30,24):
        for t1 in (10,20):
            for D2 in (9,12,15):
                mk=lambda t:f"{gl} {gh} 2 {D1} {t1} {D2} {t}"
                t=first_deco(mk,0,300)
                if t is None: continue
                r=one(mk(t)); res["multilevel"].append(dict(gl=gl,gh=gh,D1=D1,t1=t1,D2=D2,t2=t,stops=r[0],fsd=r[1]))
json.dump(res,open(f"ndlf_{name}.json","w")); print(name,"done")
