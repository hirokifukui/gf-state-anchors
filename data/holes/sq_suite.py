import subprocess,sys,json
drv=sys.argv[1]; name=drv.split('/')[-1]
L=[]
for D in range(15,55,3):
  for BT in range(5,91):
    for gl,gh in ((55,70),(50,70),(60,70)):
      L.append((gl,gh,D,BT))
inp="\n".join(f"{gl} {gh} 1 {D} {BT}" for gl,gh,D,BT in L)+"\n"
out=subprocess.run([drv],input=inp,capture_output=True,text=True).stdout.split("\n")
R={}
for k,(gl,gh,D,BT) in enumerate(L):
    f=out[k].split()
    if len(f)>=5 and f[3]=="00": R[(gl,gh,D,BT)]=float(f[4])
bt=[(R[(55,70,D,BT-1)]-v,D,BT) for (gl,gh,D,BT),v in R.items() if gl==55 and (55,70,D,BT-1) in R and v<R[(55,70,D,BT-1)]-1e-6]
nbt=sum(1 for (gl,gh,D,BT) in R if gl==55 and (55,70,D,BT-1) in R)
glv=[]; ngl=0
for (gl,gh,D,BT),v in R.items():
    if gl in (50,55) and (gl+5,70,D,BT) in R:
        ngl+=1
        if v<R[(gl+5,70,D,BT)]-1e-6: glv.append((R[(gl+5,70,D,BT)]-v,gl,D,BT))
bt.sort(reverse=True); glv.sort(reverse=True)
print(name,"GF55/70 BT pairs",nbt,"viol",len(bt),bt[:3]); print(name,"GFlow 50-60 pairs",ngl,"viol",len(glv),glv[:3])
