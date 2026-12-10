"""Table 2, grid A for OSTC4 (D3), Subsurface and DecoTengu (status-only criterion: a run counts if it completes).
Bottom time +1 min, depth +3 m and GF_low -5 points; a reversal is a heavier dive with a shorter total stop time."""
import json, meta
def load_dt(fn):
    rows={}
    for l in open(fn):
        gl,gh,D,BT,stops=json.loads(l)
        rows[(gl,gh,D,BT)]=(sum(t for _,t in stops),0.0,[tuple(s) for s in stops],"00")
    return rows
SRC=[("OSTC4","ostc4d3_bt.txt","ostc4d3_gl.txt",meta.load),
     ("Subsurface","subsurface_bt.txt","subsurface_gl.txt",meta.load),
     ("DecoTengu","decotengu_bt.jsonl","decotengu_gl.jsonl",load_dt)]
for name,fbt,fgl,ld in SRC:
    bt=ld(fbt); gl=ld(fgl)
    for kind,rows,f in (("bottom time +1",bt,meta.bt_test),("depth +3",bt,meta.depth_test),("GF_low -5",gl,meta.gl_test)):
        n,ex=f(rows)
        print(f"{name:10s} {kind:15s} reversals {len(ex):4d} / {n:5d} pairs, largest {max([e[0] for e in ex] or [0]):.3f} min")
