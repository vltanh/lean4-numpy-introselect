"""End-to-end NumPy timing. Use one fresh permutation/offset per replicate."""
import time, csv, sys
import numpy as np

def main():
    seed=8012
    n=2**20
    x=np.arange(n,dtype=float)
    y=x[::-1].copy()
    rng=np.random.default_rng(seed)
    methods={'median': np.median, 'quantile50':lambda a:np.quantile(a,.5), 'quantile95':lambda a:np.quantile(a,.95),
             'percentile95':lambda a:np.percentile(a,95)}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['version','n','trial','shape','shift','method','milliseconds'])
    for trial in range(-3,31):
        r=int(rng.integers(0,n))
        arrays={'ascending':x, 'ascending1':np.roll(x,1),'descending':y,
                'descending_uniform':np.roll(y,r),'descending_fixed':np.roll(y,7*n//8),
                'shuffled':rng.permutation(x)}
        jobs=[(s,m) for s in arrays for m in methods]
        rng.shuffle(jobs)
        for s,m in jobs:
            a=arrays[s]
            f=methods[m]
            start=time.perf_counter_ns()
            value=f(a)
            elapsed=time.perf_counter_ns()-start
            assert value==(n-1)*(.5 if m in ('median','quantile50') else .95)
            if trial>=0:
                shift={'ascending1':1,'descending_uniform':r,'descending_fixed':7*n//8}.get(s,0)
                out.writerow([np.__version__,n,trial,s,shift,m,elapsed/1e6])
if __name__=='__main__': main()
