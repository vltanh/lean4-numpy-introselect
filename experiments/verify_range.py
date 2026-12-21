"""A fixed-size sweep of two ordinary weight levels. No fitted parameters."""
import argparse
import csv
import sys
import tempfile
import numpy as np
import reproduce as r

def measure(full):
    n = 2**18 if full else 2**14
    m = n//5
    rng = np.random.default_rng(1073)
    trials = 128 if full else 8
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','m','pairs','ratio','top3_before','top3_after',
                  'median_before','median_after','top3_difference_se','median_difference_se'])
    # Couple ratio rows by reusing the same noise and record orders.
    levels = [1, 2, 4, 8, 16, 64, 256, 1024]
    rows = {R: [] for R in levels}
    for _ in range(trials):
        a = -rng.gumbel(size=n)
        for R in levels:
            y = a.copy()
            y[0] += np.log(R)
            y[n-m+1:] += np.log(R)
            x = y.copy()
            x[0],x[1] = x[1],x[0]
            topa, i = r.run(x,[3],arg=True,old=True)
            topb, j = r.run(y,[3],arg=True,old=True)
            mapped = np.where(j[:3]<2,1-j[:3],j[:3])
            assert np.array_equal(np.sort(i[:3]),np.sort(mapped))
            ma, u = r.run(x,r.med(n))
            mb, v = r.run(y,r.med(n))
            assert np.array_equal(u[n//2-1:n//2+1],v[n//2-1:n//2+1])
            rows[R].append([topa,topb,ma,mb])
    for R in levels:
        data = np.array(rows[R])/n
        se = (data[:,1::2]-data[:,::2]).std(axis=0,ddof=1)/np.sqrt(trials)
        out.writerow([n,m,trials,R,*data.mean(axis=0),*se])

if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--full',action='store_true')
    with tempfile.TemporaryDirectory() as tmp:
        r.measure = r.build(tmp)
        measure(cli.parse_args().full)
