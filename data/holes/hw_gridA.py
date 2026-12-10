"""hwOS grid A (air, 18-60 m step 3, bottom 10-90, seven GF pairs): bottom time +1 and depth +3, complete runs only."""
import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import subprocess
G=[(30,70),(30,80),(40,80),(20,70),(30,85),(50,80),(40,85)]
L=[(gl,gh,D,BT) for gl,gh in G for D in range(18,61,3) for BT in range(10,91)]
inp="\n".join(f"{gl} {gh} 1 {D} {BT}" for gl,gh,D,BT in L)+"\n"
out=subprocess.run([os.path.join(DRV,"hwos","hw_prof")],input=inp,capture_output=True,text=True).stdout.split("\n")
R={}
for k,key in enumerate(L):
    f=out[k].split()
    if len(f)>=5 and f[3]=="00": R[key]=float(f[4])
bt=[(round(R[(gl,gh,D,BT-1)]-v,2),gl,gh,D,BT) for (gl,gh,D,BT),v in R.items() if (gl,gh,D,BT-1) in R and v<R[(gl,gh,D,BT-1)]-1e-6]
nbt=sum(1 for (gl,gh,D,BT) in R if (gl,gh,D,BT-1) in R)
dp=[1 for (gl,gh,D,BT),v in R.items() if (gl,gh,D-3,BT) in R and v<R[(gl,gh,D-3,BT)]-1e-6]
ndp=sum(1 for (gl,gh,D,BT) in R if (gl,gh,D-3,BT) in R)
bt.sort(reverse=True)
print("runs",len(L),"complete",len(R)); print("bottom time +1: pairs",nbt,"reversals",len(bt),"max",bt[0][0] if bt else 0,bt[:3]); print("depth +3: pairs",ndp,"reversals",len(dp))
