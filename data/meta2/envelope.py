import json, statistics as st, sys
sys.path.insert(0,'.')
from meta import load, valid
def env_stats(rows, key_order):
    """rows: dict key->(total,...) ; envelope over lighter inputs per key_order(k)-> list of lighter neighbours (immediate) ; computed by DP in sorted order"""
    W={}
    for k in sorted(rows, key=key_order['sort']):
        r=rows[k]
        if not valid(r): continue
        w=r[0]
        for nb in key_order['lighter'](k):
            if nb in W: w=max(w,W[nb])
        W[k]=w
    ext=[W[k]-rows[k][0] for k in W]
    pos=[e for e in ext if e>1e-9]
    return len(ext),len(pos),(st.mean(ext) if ext else 0),(max(ext) if ext else 0),(st.median(pos) if pos else 0)
bt_order={'sort':lambda k:(k[0],k[1],k[2],k[3]),'lighter':lambda k:[(k[0],k[1],k[2],k[3]-1),(k[0],k[1],k[2]-3,k[3])]}
gl_order={'sort':lambda k:(k[1],k[2],k[3],-k[0]),'lighter':lambda k:[(k[0]+5,k[1],k[2],k[3])]}
def load_dt(fn):
    rows={}
    for l in open(fn):
        gl,gh,D,BT,r=json.loads(l)
        if r is None: continue
        rows[(gl,gh,D,BT)]=(sum(t for _,t in r),0.0,r,"00")
    return rows
sets=[("hwOS","hwb/out_ALL",None,"hwb/gl_all.txt"),("OSTC4+D3","o4b/bt_d3.txt",None,"o4b/gl_d3.txt"),
      ("DecoTengu","dt_all.jsonl","dt","dt_gl.jsonl"),("Subsurface","ssb/bt_ss.txt",None,"ssb/gl_ss.txt")]
import glob,os
open("hwb/out_ALL","w").write("".join(open(f).read() for f in sorted(glob.glob("hwb/out_*_*.txt"))))
print("impl | BT+depth envelope: n, padded, mean extra, max extra, median of padded | GF_low envelope: same")
for name,bt,kind,gl in sets:
    rb=load_dt(bt) if kind else load(bt); rg=load_dt(gl) if kind else load(gl)
    print(name, env_stats(rb,bt_order), env_stats(rg,gl_order))
