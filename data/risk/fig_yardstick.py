"""Figure 3: differences in modelled P(DCS) on grid A, LE1 (primary) and PLBX3."""
import sys, json, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
sys.path.insert(0,'../cert'); import model as M
from pdcs import profile
from pdcs_fast import risk
A=json.load(open('risk_all.json')); F=json.load(open('pairs_fix2.json'))
hionly={}
for r in A['set']:
    s=M.plan(r['D'],r['BT'],0.3,1.0)
    if s: seg=profile(r['D'],r['BT'],s[3],s[2]); hionly[(r['D'],r['BT'])]=(risk(seg,'PLBX3',dt=0.1),risk(seg,'LE1',dt=0.1))
def d(rows,mi,sel=lambda r:True): return np.array([100*(r['b'][mi]-r['a'][mi]) for r in rows if sel(r)])
cats=[]
for mi,mn,hi_i in ((3,'LE1',1),(2,'PLBX3',0)):
    S=[('Bottom time +1 min, no reversal',d(A['bt'],mi,lambda r:r['b'][0]>=r['a'][0])),
       ('Bottom time +1 min, reversal',d(A['bt'],mi,lambda r:r['b'][0]<r['a'][0])),
       ('Reversed vs fixed-anchor schedule',np.array([100*(x['r'][mn][0]-x['r'][mn][1]) for x in F])),
       ('GF$_\\mathrm{low}$ $-5$ points (all pairs)',d(A['gl'],mi)),
       ('Single GF 70 vs 30/70',np.array([100*(r['r']['0.7/0.7'][mi]-r['r']['0.3/0.7'][mi]) for r in A['set']])),
       ('GF$_\\mathrm{high}$ 70$\\to$100 (30/100 vs 30/70)',np.array([100*(hionly[(r['D'],r['BT'])][hi_i]-r['r']['0.3/0.7'][mi]) for r in A['set'] if (r['D'],r['BT']) in hionly]))]
    cats.append((mn,S))
fig,axs=plt.subplots(1,2,figsize=(10,3.6),sharey=True)
for ax,(mn,S) in zip(axs,cats):
    data=[s[1] for s in S][::-1]; labels=[f"{s[0]} (n={len(s[1])})" for s in S][::-1]
    ax.boxplot(data,orientation='horizontal',whis=(5,95),showfliers=False,widths=0.55,medianprops=dict(color='#1f4e79',lw=2),boxprops=dict(color='#555'),whiskerprops=dict(color='#555'),capprops=dict(color='#555'))
    rng=np.random.default_rng(0)
    for i,x in enumerate(data):
        if len(x)<=40: ax.plot(x,np.full(len(x),i+1)+rng.uniform(-0.12,0.12,len(x)),'o',ms=3,color='#c55a11',alpha=0.8)
        p95=np.percentile(x,95)
        if p95>3: ax.annotate(f"{p95:.1f} →",(2.95,i+1),ha='right',va='center',fontsize=7.5,color='#555')
    ax.axvline(0,color='#999',lw=0.8); ax.set_title(mn+(' (primary)' if mn=='LE1' else ''),fontsize=11); ax.set_xlabel('Difference in modelled P(DCS), percentage points')
    ax.set_yticks(range(1,len(labels)+1)); ax.set_yticklabels(labels,fontsize=8.5)
    ax.set_xlim(-1.5,3); ax.grid(axis='x',color='#eee')
plt.tight_layout(); plt.savefig('../../paper/figs/fig_yardstick.pdf'); plt.savefig('fig_yardstick.png',dpi=130)
for mn,S in cats:
    for name,x in S: print(mn,name,len(x),'median %+.3f p5 %+.3f p95 %+.3f'%(np.median(x),np.percentile(x,5),np.percentile(x,95)))
