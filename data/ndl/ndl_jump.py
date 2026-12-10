import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import subprocess, sys, json
DRV={"hwOS":os.path.join(DRV,"hwos","hw_prof"),"OSTC4":os.path.join(DRV,"ostc4","o4_prof"),"Subsurface":os.path.join(DRV,"subsurface","ss_ml")}
def run(drv,lines):
    out=subprocess.run([drv],input="\n".join(lines)+"\n",capture_output=True,text=True).stdout.strip().split("\n")
    R=[]
    for o in out:
        f=o.split(); R.append((float(f[4]),float(f[5])) if len(f)>=6 and f[3]=="00" else None)
    return R
name=sys.argv[1]; drv=DRV[name]
GFS=[(30,70),(70,70),(40,85),(85,85),(45,95),(95,95)]
res={"square":[],"multilevel":[]}
# square: NDL and what appears just after it
for gl,gh in GFS:
    for D in range(15,41,3):
        L=[f"{gl} {gh} 1 {D} {bt}" for bt in range(1,241)]
        R=run(drv,L)
        ndl=None
        for bt,r in zip(range(1,241),R):
            if r and r[0]>0: ndl=bt-1; break
        if ndl is None: continue
        after={k:R[ndl-1+k] for k in (1,2,5) if ndl-1+k<len(R)}
        res["square"].append(dict(gl=gl,gh=gh,D=D,ndl=ndl,after={k:v for k,v in after.items()}))
# multilevel: deep segment then shallow until the first deco obligation; compare first stop with current depth
for gl,gh in GFS:
    for D1 in (30,27,24):
        for t1 in (10,15,20):
            for D2 in (9,12,15):
                L=[f"{gl} {gh} 2 {D1} {t1} {D2} {t2}" for t2 in range(1,301)]
                R=run(drv,L)
                hit=next(((t2,r) for t2,r in zip(range(1,301),R) if r and r[0]>0),None)
                if hit: res["multilevel"].append(dict(gl=gl,gh=gh,D1=D1,t1=t1,D2=D2,t2=hit[0],stops=hit[1][0],fsd=hit[1][1]))
json.dump(res,open(f"ndl_{name}.json","w")); print(name,"done",len(res["square"]),len(res["multilevel"]))
