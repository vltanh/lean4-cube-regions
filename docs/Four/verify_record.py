"""Independent exact count for common-origin four-cube arrangements.

No floating-point geometric decisions; no third-party dependencies.
This is a development check, NOT a dependency of the Lean draft.
See README.md for the proof of the finite counting algorithm.
"""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm

Q = [(1,0,0,0),(0,5,3,2),(1,-4,-1,1),(1,1,-1,-4)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def normals(q):
    w,x,y,z=q
    d=dot(q,q)
    assert d>0
    rows=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
          (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
          (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
    cols=list(zip(*rows))
    assert all(dot(a,b)==(d*d if i==j else 0)
               for i,a in enumerate(cols) for j,b in enumerate(cols))
    return [(tuple(s*a for a in n),d) for n in cols for s in (1,-1)]

def planes_for(quats,centers=None,radii=None):
    centers=centers or [(0,0,0)]*len(quats)
    radii=radii or [1]*len(quats)
    assert all(r>0 for r in radii)
    planes=[(n,d*r+dot(n,c)) for q,c,r in zip(quats,centers,radii)
            for n,d in normals(q)]
    # Required only by the exterior-region argument for this counter.
    assert all(h>0 for _,h in planes), "origin must be strictly inside all cubes"
    return planes

def triple_vertices(planes):
    # Positive denominator, integer numerators. Scale rational rows separately.
    p=[]
    for a,b in planes:
        d=lcm(*(Fraction(v).denominator for v in (*a,b)))
        p.append((tuple(int(v*d) for v in a),int(b*d)))
    for (a,d),(b,e),(c,f) in combinations(p,3):
        bc=cross(b,c)
        det=dot(a,bc)
        if not det:
            continue
        ca=cross(c,a); ab=cross(a,b)
        v=tuple(d*u+e*w+f*t for u,w,t in zip(bc,ca,ab))
        if det<0:
            det=-det; v=tuple(-x for x in v)
        yield v,det,p

def masks(planes):
    low=[0]*len(planes); high=low.copy(); eq=low.copy(); count=0
    for v,det,p in triple_vertices(planes):
        bit=1<<count
        count+=1
        for i,(n,h) in enumerate(p):
            z=dot(n,v)-h*det
            if z<0: low[i]|=bit
            elif z>0: high[i]|=bit
            else: eq[i]|=bit
    return low,high,eq,count

def count(planes):
    n=len(planes)//6
    assert n*6==len(planes) and all(h>0 for _,h in planes)
    lo,hi,eq,nv=masks(planes)
    strict=lo+hi
    weak=[a|b for a,b in zip(lo+hi,eq+eq)]
    allv=(1<<nv)-1
    def feasible(constraints,mask=allv):
        for a in constraints:
            mask &= weak[a]
            if not mask:
                return 0
        return mask if all(mask&strict[a] for a in constraints) else 0
    per={}
    for S in range(1,1<<n):
        inside=tuple(i for i in range(n) if S>>i&1)
        outside=tuple(i for i in range(n) if not S>>i&1)
        base=tuple(6*i+j for i in inside for j in range(6))
        vb=feasible(base)
        labels={}
        for key in product(range(6),repeat=len(outside)):
            rest=tuple(6*n+6*i+j for i,j in zip(outside,key))
            mask=feasible(base+rest,vb)
            if mask:
                labels[key]=mask
        parent={k:k for k in labels}
        def find(k):
            while parent[k]!=k:
                parent[k]=parent[parent[k]]
                k=parent[k]
            return k
        for k,m in labels.items():
            for i,c in enumerate(k):
                for d in range(c+1,6):
                    other=k[:i]+(d,)+k[i+1:]
                    if other not in labels:
                        continue
                    joint=m&labels[other]
                    constraints=base+tuple(6*n+6*t+j for t,j in zip(outside,k))+(6*n+6*outside[i]+d,)
                    if joint and all(joint&strict[a] for a in constraints):
                        parent[find(k)]=find(other)
        per[S]=(len(set(map(find,labels))),len(labels))
    depths=Counter()
    for S,(nc,_) in per.items():
        depths[S.bit_count()]+=nc
    return sum(depths.values()),dict(sorted(depths.items())),per

def vertices_of_intersection(planes):
    vertices=set()
    for v,det,p in triple_vertices(planes):
        if all(dot(n,v)<=h*det for n,h in p):
            vertices.add(tuple(Fraction(a,det) for a in v))
    return vertices

def trace_stats(quats):
    planes=planes_for(quats)
    vertices=vertices_of_intersection(planes)
    active={v:tuple(frozenset(j for j in range(6)
                    if dot(planes[6*i+j][0],v)==planes[6*i+j][1])
                    for i in range(len(quats))) for v in vertices}
    trace={v:a for v,a in active.items() if all(a)}
    links=[(u,v) for u,v in combinations(trace,2)
           if all(a&b for a,b in zip(trace[u],trace[v]))]
    return (len(vertices),len(trace),len(links),
            sum(sum(map(len,a))>=4 for a in active.values()))

def audit_record():
    total,depths,per=count(planes_for(Q))
    assert (total,depths)==(183,{1:92,2:66,3:24,4:1})
    expected=[(26,26),(22,26),(10,10),(22,26),(10,10),(12,12),(6,6),
              (22,26),(10,10),(12,12),(6,6),(12,12),(6,6),(6,6),(1,1)]
    assert list(per.values())==expected
    print('record',total,depths,per)
    pair=[]
    for i,j in combinations(range(4),2):
        q=[Q[i],Q[j]]
        b=count(planes_for(q))[0]-2
        pair.append(b)
        stat=trace_stats(q)
        assert stat==((8,8,18,8) if i==0 else (14,14,20,6))
        print('pair',i,j,'beta',b,'vertices, trace vertices, links, contacts',stat)
    assert sorted(pair)==[7,7,7,11,11,11]
    for I in combinations(range(4),3):
        stat=trace_stats([Q[i] for i in I])
        assert stat==(32,32,0,0)
        print('triple',I,stat)
    stat=trace_stats(Q)
    assert stat[:3]==(44,0,0)
    print('fourfold',stat)
    hist=Counter()
    for i in range(1,4):
        for a in range(4):
            for s in [-1,1]:
                for den in [10,100]:
                    c=[(0,0,0)]*4
                    r=[1]*4
                    if a==3:
                        r[i]+=Fraction(s,den)
                    else:
                        c[i]=tuple(Fraction(s,den) if j==a else 0 for j in range(3))
                    hist[count(planes_for(Q,c,r))[0]]+=1
    assert hist==Counter({157:3,161:3,162:3,164:12,166:3,169:6,170:18})
    print('48 rational departures',dict(sorted(hist.items())))

if __name__=='__main__':
    audit_record()
