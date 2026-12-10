"""Subsurface grid A (status-only criterion) for a given driver: bottom time +1 (seven GF pairs, 18-60 m, 10-90 min)
and GF_low -5 (GF_low 50..10 at 70/80/90, bottom 10-90 step 10)."""
import subprocess, sys, json
drv=sys.argv[1]; tag=sys.argv[2]
G=[(30,70),(30,80),(40,80),(20,70),(30,85),(50,80),(40,85)]
L1=[(gl,gh,D,BT) for gl,gh in G for D in range(18,61,3) for BT in range(10,91)]
L2=[(gl,gh,D,BT) for gh in (70,80,90) for D in range(18,61,3) for BT in range(10,91,10) for gl in range(10,51,5)]
def run(L):
    inp="\n".join(f"{gl} {gh} 1 {D} {BT}" for gl,gh,D,BT in L)+"\n"
    out=subprocess.run([drv],input=inp,capture_output=True,text=True).stdout.split("\n")
    R={}
    for k,key in enumerate(L):
        f=out[k].split()
        if len(f)>=5 and f[3]=="00": R[key]=(float(f[4]),float(f[2]))
    return R
R1=run(L1); R2=run(L2)
json.dump({'bt':{"%d %d %d %d"%k:v for k,v in R1.items()},'gl':{"%d %d %d %d"%k:v for k,v in R2.items()}},open(f"ss_gridA_{tag}.json","w"))
p=[k for k in R1 if (k[0],k[1],k[2],k[3]-1) in R1]; r=[(round(R1[(k[0],k[1],k[2],k[3]-1)][0]-R1[k][0],2),)+k for k in p if R1[k][0]<R1[(k[0],k[1],k[2],k[3]-1)][0]-1e-6]
print(tag,"bottom time +1: pairs",len(p),"reversals",len(r),"max",max([x[0] for x in r] or [0]),sorted(r,reverse=True)[:3],flush=True)
p=[k for k in R2 if k[0]<=45 and (k[0]+5,k[1],k[2],k[3]) in R2]; r=[(round(R2[(k[0]+5,k[1],k[2],k[3])][0]-R2[k][0],2),)+k for k in p if R2[k][0]<R2[(k[0]+5,k[1],k[2],k[3])][0]-1e-6]
print(tag,"GF_low -5: pairs",len(p),"reversals",len(r),"max",max([x[0] for x in r] or [0]),sorted(r,reverse=True)[:3],flush=True)
