#!/usr/bin/env python3
"""gen24.py - formulas for "no 24-vertex broadcast graph has 35 edges". Needs gen23.py beside it, and only the standard library.

Hand argument (NOTES.md): in such a graph some degree-2 vertex x has neighbours of degree >=5 and 3, and its broadcast tree is forced
(1+16+7 = 24, no slack). Three exhaustive cases:
  A   some {3,d} pair has d >= 6. x is chosen so that this d is largest.
  Q   every {3,d} pair has d = 5, and no degree-2 vertex has neighbours of degrees {4,4}. Start from a {5,3} vertex.
  P   every {3,d} pair has d = 5, and some degree-2 vertex x has {4,4}. Start there (1+15+8 = 24, one tree).
Q and P are split by the number of vertices of each degree, plus a "rest" job that excludes every listed profile.

usage: gen24.py list                 all jobs
       gen24.py JOB > file.cnf       JOB is A, Q, P, Q-rest, P-rest, Q-1..Q-13 or P-1..P-18
       gen24.py JOB EDGES > file     the same with another edge count (36 for controls; whole cases only)"""
import sys
import gen23 as g
g.PAIRS.update({'53':(5,3,(1,)),'53x':(5,3,()),'44x':(4,4,())})
# number of vertices of degree 4, 5, 6, ...; degrees 2 and 3 follow from 24 vertices and 35 edges
PROFILES={'Q':[{5:2},{5:3},{4:1,5:3},{4:2,5:3},{5:4},{4:1,5:2,6:1},{4:1,5:4},{4:2,5:2,6:1},{5:3,6:1},{4:2,5:4},{5:5},{4:1,5:3,6:1},{5:3,7:1}],
 'P':[{4:2,5:1},{4:3,5:1},{4:4,5:1},{4:2,5:2},{4:5,5:1},{4:3,5:2},{4:6,5:1},{4:4,5:2},{4:2,5:3},{4:7,5:1},{4:5,5:2},{4:3,5:3},{4:2,5:2,6:1},{4:8,5:1},{4:6,5:2},{4:4,5:3},{4:2,5:4},{4:3,5:2,6:1}]}
class Base(g.Whole):
    def local(self):
        super().local()                                   # neighbours >=3, one >=4; everyone has a neighbour >=3
        for v in range(self.n):
            W=self.nbrs(v)
            for w,y in g.combinations(W,2):               # degree 2: {4+,4+} or {3,5+}
                for a,b in ((w,y),(y,w)): self.add(self.ge(v,3),-self.e(v,a),-self.e(v,b),self.ge(a,4),self.ge(b,5))
            for tr in g.combinations(W,3):                # degree 3 with two degree-2 neighbours: third has degree >=4 (3,2,2 reaches 22)
                for i in range(3):
                    p,q=[tr[j] for j in range(3) if j!=i]; w=tr[i]
                    self.add(self.ge(v,4),-self.e(v,p),-self.e(v,q),-self.e(v,w),self.ge(p,3),self.ge(q,3),self.ge(w,4))
class CaseA(Base):
    def __init__(self,m=35,sources=range(24)):
        t=g.trees(5,3,n=24); assert len(t)==1; super().__init__('53',t[0],sources,m=m,n=24)
    def exclude(self):
        for v in range(self.n):
            for w,y in g.combinations(self.nbrs(v),2):
                for a,b in ((w,y),(y,w)):
                    for d in range(6,self.maxdeg+1): self.add(self.ge(v,3),-self.e(v,a),-self.e(v,b),self.ge(a,4),-self.ge(b,d),self.ge(1,d))
        self.add(self.ge(1,6))
class CaseQP(Base):
    """Adds lemmas L1-L3 (NOTES.md), each a consequence of zero slack. profile: None, 'rest' or a dictionary degree -> number of vertices."""
    def __init__(self,which,m=35,profile=None,sources=range(24)):
        self.which,self.profile=which,profile; t=g.trees(*((5,3) if which=='Q' else (4,4)),n=24); assert len(t)==1
        super().__init__('53x' if which=='Q' else '44x',t[0],sources,m=m,n=24)
    def both(self,a,b):
        z=self.fresh(); self.add(-z,a); self.add(-z,b); self.add(z,-a,-b); return z
    def exclude(self):
        n=self.n; n4={};n3={}
        for w in range(n):
            N=self.nbrs(w); n4[w]=self.count([self.both(self.e(w,u),self.ge(u,4)) for u in N],1); n3[w]=self.count([self.both(self.e(w,u),self.ge(u,3)) for u in N],2)
        first={w:self.fresh() for w in range(n)}
        for w in range(n): self.add(-first[w],n4[w][0]); self.add(-first[w],n3[w][1])
        for v in range(n):
            for w,y in g.combinations(self.nbrs(v),2):
                for a,b in ((w,y),(y,w)):                                   # a: degree-3 neighbour, b: its partner
                    h=[self.ge(v,3),-self.e(v,a),-self.e(v,b),self.ge(a,4)]
                    self.add(*h,first[b]); self.add(*h,n3[a][0])            # L1
                    self.add(*h,-self.ge(b,6))
                h=[self.ge(v,3),-self.e(v,w),-self.e(v,y),self.ge(w,5),self.ge(y,5)]
                if self.which=='Q': self.add(*h)
                else: self.add(*h,first[w],first[y]); self.add(*h,n3[w][0]); self.add(*h,n3[y][0])   # L2
        T=[]
        for y in range(n):                                                  # t_y <-> degree 3 and touches a degree-2 vertex
            t=self.fresh(); self.add(-t,-self.ge(y,4)); self.add(-t,self.ge(y,3)); hs=[]
            for u in self.nbrs(y): z=self.fresh(); self.add(-z,self.e(y,u)); self.add(-z,-self.ge(u,3)); hs.append(z); self.add(t,self.ge(y,4),-self.ge(y,3),-self.e(y,u),self.ge(u,3))
            self.add(-t,*hs); T.append(t)
        ex=[self.ge(v,d) for v in range(n) for d in range(5,self.maxdeg+1) if self.ge(v,d)!=-self.true]
        c0=3*n-2*self.m; top=n-c0; tc=self.count(T,n); xc=self.count(ex,top+1)
        if c0>0: self.add(tc[c0-1])
        for j in range(1,top+1): self.add(-xc[j-1],tc[c0+j-1])              # L3
        self.add(-xc[top])
        if self.profile is None: return
        at={d:self.count([self.ge(v,d) for v in range(n)],n) for d in range(4,self.maxdeg+1)}      # at[d][j-1]: at least j vertices of degree >= d
        def exactly(p):
            """literals that are all true exactly when the degrees above 3 follow profile p"""
            L=[]
            for d in at:
                k=sum(c for q,c in p.items() if q>=d); L+=([at[d][k-1]] if k else [])+([-at[d][k]] if k<n else [])
            return L
        if self.profile=='rest':
            for p in PROFILES[self.which]: self.add(*[-l for l in exactly(p)])
        else:
            for l in exactly(self.profile): self.add(l)
def jobs(): return ['A','Q-rest','P-rest']+[f'{c}-{i+1}' for c in 'QP' for i in range(len(PROFILES[c]))]
def describe(j):
    if j[1:]=='' or j.endswith('rest'): return ''
    p=PROFILES[j[0]][int(j[2:])-1]; k=2+sum((d-3)*c for d,c in p.items()); return f'{k} vertices of degree 2, {24-k-sum(p.values())} of degree 3, '+', '.join(f'{c} of degree {d}' for d,c in sorted(p.items()))
def make(j,m=35):
    if j=='A': return CaseA(m)
    c,_,r=j.partition('-'); assert m==35 or not r
    return CaseQP(c,m,None if not r else 'rest' if r=='rest' else PROFILES[c][int(r)-1])
if __name__=='__main__':
    if sys.argv[1]=='list':
        for j in jobs(): print(j,describe(j))
    else: m=int(sys.argv[2]) if len(sys.argv)>2 else 35; sys.stdout.write(make(sys.argv[1],m).dimacs(f'24/{m} {sys.argv[1]}'))
