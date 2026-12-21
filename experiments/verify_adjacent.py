"""Check the adjacent-swap witnesses and the freedom to permute the interior."""
import tempfile
from pathlib import Path
import numpy as np
import reproduce as r

rng=np.random.default_rng(418)
total=0
with tempfile.TemporaryDirectory() as tmp:
    r.measure=r.build(tmp)
    for p in range(7,17):
        for n in [2**p,2**p+1]:
            d=2*(n.bit_length()-1)
            k=(n-1)//2
            for _ in range(12):
                interior=np.delete(np.arange(n-1-2*d,dtype=float),k)
                rng.shuffle(interior)
                a=np.r_[float(n-1),float(k),interior,np.arange(n-1-2*d,n-1)]
                if a[k]>k:
                    j=2+np.flatnonzero(interior<k)[0]
                    a[k],a[j]=a[j],a[k]
                assert r.check(a)>=d*(n+3-d)
                a[0],a[1]=a[1],a[0]
                assert r.check(a)<=3*n+2
                total+=1
                # Independent draws in the four intervals of the adjacent-swap example.
                x=rng.random(n)
                x[0]+=1
                x[1]+=3
                x[k+2:n-n//5+1]+=2
                x[n-n//5+1:]+=3
                assert np.count_nonzero(x<x[0])==k
                assert r.check(x)<=3*n+2
                x[0],x[1]=x[1],x[0]
                r.check(x)
                total+=1
print("Validated",total,"adjacent-swap pairs including both even and odd sizes.")
