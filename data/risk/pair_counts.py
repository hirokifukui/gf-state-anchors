import sys; sys.path.insert(0,'../cert')
from model import plan
GFS=[(0.3,0.7),(0.3,0.8),(0.4,0.8),(0.2,0.7),(0.3,0.85),(0.5,0.8),(0.4,0.85)]
n=r=0
for lo,hi in GFS:
  for D in range(18,61,3):
    prev=None
    for BT in range(10,91):
      s=plan(D,BT,lo,hi)
      if s and prev and prev[0]>0:
        n+=1; r+= s[0]<prev[0]
      prev=s
print('bt pairs (lighter needs stops)',n,'reversed',r)
n=r=0
for hi in (0.7,0.8,0.9):
  for D in range(18,61,3):
    for BT in range(10,91,10):
      for lo in [x/100 for x in range(15,51,5)]:
        a=plan(D,BT,lo,hi); b=plan(D,BT,round(lo-0.05,2),hi)
        if a and b and a[0]>0:
          n+=1; r+= b[0]<a[0]
print('gl pairs',n,'reversed',r)
