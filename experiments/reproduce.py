"""Reproduce the comparison table, check layouts and test the probabilistic model."""
import argparse
from collections import Counter
import csv
import ctypes as ct
from fractions import Fraction
from itertools import permutations
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

ROOT=Path(__file__).resolve().parent

def build(tmp):
    path=Path(tmp)/"measure.so"
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(ROOT/"measure.cpp"),"-o",str(path)],check=True)
    fn=ct.CDLL(str(path)).evaluate
    fn.argtypes=[ct.c_void_p,ct.c_int64,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_int]
    fn.restype=ct.c_int64
    return fn

def run(x,ks,*,arg=False,old=False):
    a=np.array(x,dtype=np.float64,order="C",copy=True)
    ks=np.ascontiguousarray(ks,dtype=np.int64)
    assert a.ndim==ks.ndim==1 and 0<=ks[0]<=ks[-1]<len(a) and all(ks[1:]>ks[:-1])
    ix=np.empty(len(a),np.int64) if arg else None
    count=measure(a.ctypes.data,len(a),ks.ctypes.data,len(ks),ix.ctypes.data if arg else None,int(old))
    return count,ix if arg else a

def med(n):
    return sorted({(n-1)//2,n//2,n-1})

def check(x):
    n=len(x)
    ks=med(n)
    count,ordered=run(x,ks)
    assert np.array_equal(ordered,np.partition(x,ks))
    assert np.mean(ordered[(n-1)//2:n//2+1])==np.median(x)
    k=n//2
    count_old,ix=run(x,[k],arg=True,old=True)
    count_new,ix2=run(x,[k],arg=True)
    assert count_old==count_new and np.array_equal(ix,ix2)
    assert x[ix[k]]==ordered[k] and np.all(x[ix[:k]]<ordered[k]) and np.all(x[ix[k+1:]]>ordered[k])
    # Multi-index calls bypass the optional single-rank SIMD backend.
    assert np.array_equal(np.argpartition(x,ks),run(x,ks,arg=True)[1])
    return count

def high_passes(a,b):
    # Independent translation of only the sampled-pivot phase, ignoring the cap.
    a=list(a)
    h=len(a)-1
    passes=0
    while h+1-b>=2:
        mid=h//2
        if a[h]<a[mid]: a[h],a[mid]=a[mid],a[h]
        if a[h]<a[0]: a[h],a[0]=a[0],a[h]
        if a[0]<a[mid]: a[0],a[mid]=a[mid],a[0]
        a[mid],a[1]=a[1],a[mid]
        i,j=1,h
        p=a[0]
        while True:
            i+=1
            while a[i]<p: i+=1
            j-=1
            while a[j]>p: j-=1
            if j<i: break
            a[i],a[j]=a[j],a[i]
        a[j],a[0]=a[0],a[j]
        assert j==p and i==j+1 and p>=b
        h=j-1
        passes+=1
        assert sorted(a[:h+1])==list(range(h+1))
        if h>=b:
            assert a[0]>=b and all(x<b for x in a[1:b+1])
    return passes

def exhaustive():
    laws=[{0:Fraction(1)},{0:Fraction(1)}]
    for m in range(2,9):
        b=4*m
        hist=Counter()
        for ordering in permutations(range(b,b+m)):
            x=[ordering[0],*range(b),*ordering[1:]]
            hist[high_passes(x,b)]+=1
        expected=Counter()
        for j in range(m-1):
            for t,prob in laws[j].items():
                expected[t+1]+=Fraction(2*(m-1-j),m*(m-1))*prob
        assert {t:Fraction(v,math.factorial(m)) for t,v in hist.items()}==expected
        laws.append(expected)
        if m>=3:
            assert sum(t*v for t,v in expected.items())==Fraction(2,3)*sum(Fraction(1,i) for i in range(1,m+1))-Fraction(2,9)
    print("Exact probability distributions agree for all 46,232 high-block permutations (m=2..8).",file=sys.stderr)

def results(full):
    rng=np.random.default_rng(777)
    for n in list(range(7,161))+[999,1000,4097,8192,65537]:
        check(rng.permutation(n).astype(float))
        check(np.roll(np.arange(n,dtype=float),1))
    print("Native value and index layouts matched for 318 random and rotated inputs.",file=sys.stderr)
    writer=csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(["n","replicates","sorted_median_count","rotated_median_count","rotated_quantile_count","block_per_key","swapped_per_key","gumbel_block_per_key","gumbel_swapped_per_key","swapped_se","gumbel_swapped_se"])
    for p in (range(8,21,2) if full else (8,12,16)):
        n=1<<p
        m=n//5
        b=n-m
        k=n//2
        x=np.arange(n,dtype=float)
        sorted_count=check(x)
        y=np.roll(x,1)
        rc=check(y)
        d=2*p
        assert rc>=d*(n+3-d)
        qc,aq=run(y,[0,*med(n)])
        assert np.array_equal(aq,np.partition(y,[0,*med(n)]))
        assert .5*(aq[k-1]+aq[k])==np.quantile(y,0.5)==np.percentile(y,50)
        assert qc>=n-1+d*(n+2-d)
        reps=128 if full else 8
        rows=[]
        for j in range(reps):
            a=rng.random(n)
            a[b:]+=1
            c1=run(a,med(n))[0]
            if j==0: assert c1==check(a)
            a[0],a[b]=a[b],a[0]
            c2=run(a,med(n))[0]
            if j==0: assert c2==check(a)
            # Negated Gumbel-top-k scores. Underlying weights are 1 and n^-2.
            u=-rng.gumbel(size=n)
            u[b:]+=2*math.log(n)
            c3,idx=run(u,[k],arg=True,old=True)
            if j==0: assert np.all(u[idx[:k]]<u[idx[k]]) and np.all(u[idx[k+1:]]>u[idx[k]])
            u[0],u[b]=u[b],u[0]
            c4,idx=run(u,[k],arg=True,old=True)
            if j==0: assert np.all(u[idx[:k]]<u[idx[k]]) and np.all(u[idx[k+1:]]>u[idx[k]])
            rows.append([c1,c2,c3,c4])
        z=np.array(rows)/n
        vals=[*z.mean(axis=0),*(z.std(axis=0,ddof=1)/math.sqrt(reps))[[1,3]]]
        writer.writerow([n,reps,sorted_count,rc,qc,*[f"{v:.6f}" for v in vals]])
        sys.stdout.flush()

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true",help="128 pairs at each size up to 2^20")
    args=parser.parse_args()
    print("Native NumPy",np.__version__,file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        measure=build(tmp)
        exhaustive()
        results(args.full)
