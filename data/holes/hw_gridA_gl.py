"""hwOS grid A, GF_low lowered by 5 (GF_low 50..10 at GF_high 70/80/90, 18-60 m, bottom 10-90 step 10), complete runs only (hw_prof harness)."""
import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import subprocess, json
L=[(gl,gh,D,BT) for gh in (70,80,90) for D in range(18,61,3) for BT in range(10,91,10) for gl in range(10,51,5)]
inp="\n".join(f"{gl} {gh} 1 {D} {BT}" for gl,gh,D,BT in L)+"\n"
out=subprocess.run([os.path.join(DRV,"hwos","hw_prof")],input=inp,capture_output=True,text=True).stdout.split("\n")
R={}
for k,key in enumerate(L):
    f=out[k].split()
    if len(f)>=5 and f[3]=="00": R[key]=(float(f[4]),float(f[2]))
json.dump({"%d %d %d %d"%k:v for k,v in R.items()},open("hw_gridA_gl.json","w"))
pairs=[k for k in R if k[0]<=45 and (k[0]+5,k[1],k[2],k[3]) in R]
rev=sorted([(round(R[(k[0]+5,k[1],k[2],k[3])][0]-R[k][0],2),)+k for k in pairs if R[k][0]<R[(k[0]+5,k[1],k[2],k[3])][0]-1e-6],reverse=True)
print("runs",len(L),"complete",len(R),"GF_low -5: pairs",len(pairs),"reversals",len(rev),"max",rev[0][0] if rev else 0,rev[:3])
