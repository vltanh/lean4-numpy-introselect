"""Test the public median/quantile separation and the exact alternating cost."""
import csv, sys, tempfile
import numpy as np
import reproduce as R
from verify_rotations import instrument

def trials():
    for n in [*range(80,1300),*range(4090,4100),*range(65533,65539),2**20,2**20+1]:
        x=np.arange(n,dtype=float)[::-1].copy()
        yield n,x

def check():
    with tempfile.TemporaryDirectory() as tmp:
        R.measure=instrument(tmp)
        hits=0
        core=0
        rng=np.random.default_rng(925)
        for n,x in trials():
            D=2*(n.bit_length()-1)
            for k in sorted({D+1,(n-1)//2,int(.95*(n-1)),n-D-1}):
                if D+1<=k<=n-D-1:
                    assert R.run(x,[0,k])[0]==n-1+D*(n+2-D)
                    hits+=1
            core_input=x.copy()
            keep=2*D+4
            if n>2*keep:
                rng.shuffle(core_input[keep:-keep])
                assert R.run(core_input,[0,(n-1)//2])[0]==n-1+D*(n+2-D)
                core+=1
    print('Descending exact-prefix tests:',hits,file=sys.stderr)
    print('Permuted-interior tests:',core,file=sys.stderr)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','median','quantile50','percentile95','minimum_and_ordinary'])
    with tempfile.TemporaryDirectory() as tmp:
        R.measure=R.build(tmp)
        for n,x in trials():
            D=2*(n.bit_length()-1)
            med=R.check(x)
            assert med==(2*n+2 if n%2==0 else (3*n+1)//2)
            q50,a=R.run(x,[0,(n-1)//2,(n-1)//2+1,n-1])
            assert np.quantile(x,0.5)==np.median(x)==(n-1)/2
            assert np.array_equal(a,np.partition(x,[0,(n-1)//2,(n-1)//2+1,n-1]))
            minwork=n-1+D*(n+2-D)
            assert q50>=minwork
            k=int(.95*(n-1))
            q95,b=R.run(x,[0,k,k+1,n-1])
            assert np.array_equal(b,np.partition(x,[0,k,k+1,n-1]))
            assert np.percentile(x,95)==.95*(n-1)
            if k<=n-D-1: assert q95>=minwork
            if n in [256,512,1024,4096,65536,2**20,2**20+1]:
                out.writerow([n,med,q50,q95,minwork])

if __name__=='__main__': check()
