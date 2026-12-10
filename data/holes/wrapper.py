"""Monotone wrapper (pad last stop to the largest total of any lighter input) on the grid-A data, status-only criterion.
hwOS: hw_gridA.json / hw_gridA_gl.json (hw_prof). OSTC4, Subsurface: meta/*.txt. DecoTengu: meta/*.jsonl."""
import os
DATA=os.environ.get("GF_DATA",os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRV=os.environ.get("GF_DRIVERS",os.path.join(os.path.dirname(DATA),"drivers","build"))
import json, statistics as st, sys
sys.path.insert(0,os.path.join(DATA,'meta'))
src=open(os.path.join(DATA,'meta','meta.py')).read().split('if __name__')[0].replace('def valid(r): return r[3]=="00" and not any(t>=99 for _,t in r[2])','def valid(r): return r[3]=="00"')
exec(src)
def env(rows,lighter,sortkey):
    W={}
    for k in sorted(rows,key=sortkey):
        w=rows[k]
        for nb in lighter(k):
            if nb in W: w=max(w,W[nb])
        W[k]=w
    ext=[W[k]-rows[k] for k in W]; pos=[e for e in ext if e>1e-9]
    return len(ext),len(pos),st.mean(ext),max(ext)
btL=lambda k:[(k[0],k[1],k[2],k[3]-1),(k[0],k[1],k[2]-3,k[3])]; btS=lambda k:k
glL=lambda k:[(k[0]+5,k[1],k[2],k[3])]; glS=lambda k:(k[1],k[2],k[3],-k[0])
M=os.path.join(DATA,'meta',''); H=os.path.join(DATA,'holes','')
def fromtxt(f): return {k:r[0] for k,r in load(M+f).items() if valid(r)}
def fromjson(f,part=None):
    d=json.load(open(H+f)); d=d[part] if part else d
    return {tuple(map(int,k.split())):v[0] for k,v in d.items()}
def fromjl(f):
    R={}
    for l in open(M+f):
        gl,gh,D,BT,st_=json.loads(l)[:5]
        if st_ is not None: R[(gl,gh,D,BT)]=sum(s[1] for s in st_)
    return R
sets=[('hwOS',fromjson('hw_gridA.json'),fromjson('hw_gridA_gl.json')),('OSTC4',fromtxt('ostc4d3_bt.txt'),fromtxt('ostc4d3_gl.txt')),
      ('DecoTengu',fromjl('decotengu_bt.jsonl'),fromjl('decotengu_gl.jsonl')),('Subsurface',fromtxt('subsurface_bt.txt'),fromtxt('subsurface_gl.txt'))]
for name,bt,gl in sets:
    a=env(bt,btL,btS); b=env(gl,glL,glS)
    print(f"{name}: bottom time/depth padded {a[1]}/{a[0]} mean {a[2]:.3f} max {a[3]:.2f} | GF_low padded {b[1]}/{b[0]} mean {b[2]:.3f} max {b[3]:.2f}")
