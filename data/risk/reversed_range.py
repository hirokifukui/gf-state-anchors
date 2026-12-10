"""§5: range of modelled risk over the reversed bottom-time pairs of grid A (both members, in %), from risk_all.json."""
import json
R=json.load(open('risk_all.json'))['bt']
rev=[r for r in R if r['b'][0]<r['a'][0]-1e-9]
for k,name in ((2,'PLBX3'),(3,'LE1')):
    v=[100*r[s][k] for r in rev for s in ('a','b')]
    print(f"{name}: {len(rev)} reversed pairs, risk {min(v):.2f}-{max(v):.2f} %")
