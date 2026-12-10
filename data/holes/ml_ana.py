import json,sys
from collections import defaultdict
from ml_suite import tissues
R=json.load(open(sys.argv[1]))
stat=defaultdict(lambda:[0,0,0.0,None])
for r in R:
    if not r['a'] or not r['b'] or len(r['a'])<5 or len(r['b'])<5: continue
    if r['a'][3]!='00' or r['b'][3]!='00': continue
    A=float(r['a'][4]); B=float(r['b'][4])
    kind=r['kind']
    if kind.startswith('longer2') or kind=='rev_longer1':
        x,q=tissues(r['base']); kind+=('_loading' if max(x)<=q else '_offgas')
    if kind=='rep_si': viol=B>A+1e-6; mag=B-A
    else: viol=B<A-1e-6; mag=A-B
    key=(kind,)
    s=stat[key]; s[0]+=1
    if viol:
        s[1]+=1
        if mag>s[2]: s[2]=mag; s[3]=(r['gl'],r['gh'],r['base'],r['alt'],A,B)
for k in sorted(stat):
    n,v,m,ex=stat[k]; print(f"{k[0]:24s} pairs {n:4d} viol {v:4d} max {m:6.2f}  {ex if v else ''}")
