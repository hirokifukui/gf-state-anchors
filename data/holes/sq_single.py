"""Bottom-time +1 min test on one grid (15-54 m step 3, bottom 5-120 min) for GF 30/70, 55/70, 55/55, 70/70.
A pair counts if both runs complete (status 00). Reversal: heavier dive with shorter total stop time."""
import subprocess,sys
drv=sys.argv[1]; name=drv.split('/')[-1]
G=((30,70),(55,70),(55,55),(70,70))
L=[(gl,gh,D,BT) for D in range(15,55,3) for BT in range(5,121) for gl,gh in G]
inp="\n".join(f"{gl} {gh} 1 {D} {BT}" for gl,gh,D,BT in L)+"\n"
out=subprocess.run([drv],input=inp,capture_output=True,text=True).stdout.split("\n")
R={}
for k,(gl,gh,D,BT) in enumerate(L):
    f=out[k].split()
    if len(f)>=5 and f[3]=="00": R[(gl,gh,D,BT)]=float(f[4])
for gl,gh in G:
    pairs=[(D,BT) for (a,b,D,BT) in R if (a,b)==(gl,gh) and (gl,gh,D,BT-1) in R]
    rev=sorted([(round(R[(gl,gh,D,BT-1)]-R[(gl,gh,D,BT)],2),D,BT) for D,BT in pairs if R[(gl,gh,D,BT)]<R[(gl,gh,D,BT-1)]-1e-6],reverse=True)
    print(f"{name} GF {gl}/{gh}: pairs {len(pairs)} reversals {len(rev)} max {rev[0][0] if rev else 0} top {rev[:3]}",flush=True)
