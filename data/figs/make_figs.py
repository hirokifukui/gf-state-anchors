import json, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
C1,C2,C3,GR="#257de0","#f47230","#00b894","#6b6b6b"
plt.rcParams.update({"font.size":9,"axes.spines.top":False,"axes.spines.right":False,"axes.grid":True,"grid.color":"#e6e6e6","grid.linewidth":0.6,"axes.edgecolor":"#9c9c9c","lines.linewidth":2})
# Fig 2: bottom-time paradox in hwOS
d=json.load(open("hw24.json"))
fig,ax=plt.subplots(figsize=(4.6,3.0))
for g,c,lab in (("30",C1,"GF 30/70"),("55",C2,"GF 55/70")):
    x=[a for a,b in d[g] if b is not None]; y=[b for a,b in d[g] if b is not None]
    ax.plot(x,y,color=c,marker="o",ms=3.5,label=lab)
    ax.annotate(lab,(x[-1],y[-1]),xytext=(4,0),textcoords="offset points",va="center",color="#1f1f1f")
ax.annotate("one more minute,\n4 min less deco",xy=(106,139),xytext=(94,150),arrowprops=dict(arrowstyle="->",color="#1f1f1f",lw=0.8),color="#1f1f1f")
ax.set_xlabel("bottom time at 24 m (min)"); ax.set_ylabel("total stop time (min)")
ax.set_xlim(91,125)
fig.tight_layout(); fig.savefig("fig_bt_paradox_hwos.pdf"); fig.savefig("fig_bt_paradox_hwos.png",dpi=200)
# Figure 4: example severity-keyed rule
tau=14.4; L={"lenient":(0.95,0.70,C1),"normal":(0.90,0.62,C2),"strict":(0.85,0.55,C3)}
fig,(a,b)=plt.subplots(1,2,figsize=(7.2,3.0))
ks=[i*0.25 for i in range(0,121)]
for n,(hi,lo,c) in L.items():
    a.plot(ks,[hi-(hi-lo)*min(1,k/tau) for k in ks],color=c,label=n)
    a.annotate(n,(30,lo),xytext=(3,0),textcoords="offset points",va="center",color="#1f1f1f")
a.set_xlabel("severity key: deco time at GF 100 (min)"); a.set_ylabel("GF used for the ascent")
a.set_xlim(0,36); a.set_ylim(0.5,1.0)
depth_m=[12,18,24,30,40]
ndl={"lenient":[151,53,27,17,10],"normal":[136,49,24,15,9],"strict":[118,43,22,14,8],"GF 70 (30/70 default)":[82,29,15,10,6]}  # from single/results_severity_rule.txt
cols={"lenient":C1,"normal":C2,"strict":C3,"GF 70 (30/70 default)":GR}
for n,v in ndl.items():
    b.plot(depth_m,v,color=cols[n],marker="o",ms=3.5,ls="--" if n.startswith("GF") else "-",label=n)
b.set_yscale("log"); b.set_xlabel("depth (m)"); b.set_ylabel("no-stop time (min, log)")
b.set_yticks([5,10,20,50,100,150]); b.set_yticklabels(["5","10","20","50","100","150"])
b.legend(frameon=False,fontsize=8)
fig.tight_layout(); fig.savefig("fig_severity_rule.pdf"); fig.savefig("fig_severity_rule.png",dpi=200)
print("ok")
