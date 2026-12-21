"""Reproduce the sparse geometric example and four finite combinatorial checks."""
import argparse
from itertools import product, permutations
import math, tempfile
import numpy as np
import csv, sys
import reproduce as r

def finite():
    # Check the deterministic disorder inequality on every permutation.
    tot = 0
    for m in range(2,10):
        for order in permutations(range(m)):
            seq=order[1:]+order[:1]
            inv=sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])
            # Simulate the entire sequence including the body, in real key ranks.
            b=4*m
            x=[order[0]+b,*range(b),*(v+b for v in order[1:])]
            assert 2*r.high_passes(x,b)+inv>=m-1
            tot+=1
    print("Inversion test:",tot,"permutations",file=sys.stderr)
    cnt=0
    for s in range(5,19):
        # Sentinel positions 1 and s-1 contain the low and high sample.
        for shape in product([0,1],repeat=s-3):
            small=[None,1,*shape,0]
            rank=sum(small[1:])
            left=[i for i in range(1,rank+1) if not small[i]]
            right=[j for j in range(s-1,rank,-1) if small[j]]
            a=list(range(s)); i,j=1,s-1
            while True:
                i+=1
                while small[a[i]]: i+=1
                j-=1
                while not small[a[j]]: j-=1
                if i>j: break
                a[i],a[j]=a[j],a[i]
            assert j==rank and i==rank+1
            assert len(left)==len(right)
            for p,q in zip(left,right):
                assert (a[p],a[q])==(q,p)
                assert sum(small[1:p+1])+sum(small[q:])==p
                assert sum(small[p+1:q])==rank-p
                if p>=rank-1: assert sum(small[rank+1:q])<=1
                if q==rank+1: assert all(small[p+1:rank+1])
            cnt+=1
    print("Matching and boundary tests:",cnt,"binary patterns",file=sys.stderr)
    for s in range(2,400):
        j=np.arange(s,dtype=np.int64)
        assert np.all((s-j)*(s-1-j)*(s-1) >= s*(s-1-j)**2)
    print("Endpoint stochastic comparison verified for counts 2..399.",file=sys.stderr)

def measure(full):
    rng=np.random.default_rng(27182)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','m','reps','tv','forward_kl','reverse_kl','original_k3','swapped_k3',
                  'original_median','swapped_median','swapped_k3_se','swapped_median_se',
                  'same_top_three','certificate_holds'])
    for e in ([10,12,14,16,18,20] if full else [10,14,16]):
        n=2**e; d=2*e; m=3*d; b=n-m
        # The smallest weight occupies the FIRST position of the upper block.
        costs=(2*np.log(np.log(n))+np.log(16)*np.r_[m,1:m]).astype(float)
        weights=np.exp(-costs)
        Z=b+weights.sum()
        tv=b*(1/Z-1/n)
        kl=np.log(n/Z)-np.dot(weights,costs)/Z
        reverse=np.log(Z/n)+costs.sum()/n
        reps=64 if full else 6
        data=[]; same=cert=0
        for it in range(reps):
            x=-rng.gumbel(size=n)
            x[b:]+=costs
            u,i=r.run(x,[3],arg=True,old=True)
            v,_=r.run(x,r.med(n))
            chosen=i[:3].copy()
            y=x.copy()
            y[0],y[b]=y[b],y[0]
            w,j=r.run(y,[3],arg=True,old=True)
            z,_=r.run(y,r.med(n))
            ids=j[:3]
            back=np.where(ids==b,0,np.where(ids==0,b,ids))
            assert np.array_equal(np.sort(chosen),np.sort(back))
            same+=1
            if it==0:
                assert r.check(y)==z and r.check(x)==v
                assert np.array_equal(np.sort(chosen),np.sort(np.argsort(x)[:3]))
            seq=np.r_[x[b+1:],x[b]]
            I=int(np.sum(np.triu(seq[:,None]>seq[None,:],1)))
            if min(seq)>max(x[:b]):
                t=min(d,(m-I)//2)
                assert min(w,z)>=max(t,0)*b
                cert+=int(t==d)
            data.append([u,w,v,z])
        a=np.array(data)/n
        out.writerow([n,m,reps,tv,kl,reverse,*a.mean(axis=0),
                      *(a.std(axis=0,ddof=1)/np.sqrt(reps))[[1,3]],same,cert])
        sys.stdout.flush()
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--full",action="store_true")
    p.add_argument("--skip-checks",action="store_true")
    args=p.parse_args()
    if not args.skip_checks: finite()
    with tempfile.TemporaryDirectory() as tmp:
        r.measure=r.build(tmp)
        measure(args.full)
