import sys
def load(fn, anchor_float=False):
    rows={}
    for l in open(fn):
        if "|" not in l: continue
        head,rest=l.split("|",1); h=head.split()
        d,bt,gl,gh,anc=h[:5]; st=h[5] if len(h)>5 else "00"
        stops=[(float(s.split()[1]),float(s.split()[3])) for s in rest.split(";") if s.strip().startswith("S")]
        rows[(int(gl),int(gh),int(float(d)),int(float(bt)))]=(sum(t for _,t in stops),float(anc),stops,st)
    return rows
def valid(r): return r[3]=="00"   # status-only: a run counts if the planner completes it
def bt_test(rows):
    n=0;ex=[]
    for (gl,gh,D,BT),b in rows.items():
        a=rows.get((gl,gh,D,BT-1))
        if not a or not valid(a) or not valid(b): continue
        n+=1
        if b[0]<a[0]-1e-6: ex.append((round(a[0]-b[0],3),gl,gh,D,BT,round(a[1],2),round(b[1],2)))
    return n,ex
def depth_test(rows):
    n=0;ex=[]
    for (gl,gh,D,BT),b in rows.items():
        a=rows.get((gl,gh,D-3,BT))
        if not a or not valid(a) or not valid(b): continue
        n+=1
        if b[0]<a[0]-1e-6: ex.append((round(a[0]-b[0],3),gl,gh,D,BT))
    return n,ex
def gl_test(rows):
    n=0;ex=[]
    for (gl,gh,D,BT),b in rows.items():
        a=rows.get((gl+5,gh,D,BT))   # b has lower GF_low (more conservative)
        if not a or not valid(a) or not valid(b): continue
        n+=1
        if b[0]<a[0]-1e-6: ex.append((round(a[0]-b[0],3),gl+5,gl,gh,D,BT,round(a[1],2),round(b[1],2)))
    return n,ex
if __name__=="__main__":
    kind,fn=sys.argv[1],sys.argv[2]
    rows=load(fn)
    f={"bt":bt_test,"depth":depth_test,"gl":gl_test}[kind]
    n,ex=f(rows); ex.sort(key=lambda e:-e[0])
    print(f"{fn} {kind}: pairs {n} violations {len(ex)} max {ex[0][0] if ex else 0}")
    for e in ex[:4]: print("  ",e)
