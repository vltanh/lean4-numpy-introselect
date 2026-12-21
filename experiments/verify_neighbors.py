"""Geometric example with adjacent records, including the 95th percentile."""
import argparse
import csv
import sys
import tempfile
import numpy as np
import reproduce as r

def measure(full):
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['n', 'm', 'pairs', 'top3_before', 'top3_after', 'median_before',
                  'median_after', 'q95_before', 'q95_after', 'same_top_three'])
    rng = np.random.default_rng(40620)
    for e in ([10, 12, 14, 16, 18, 20] if full else [10, 16]):
        n, m = 2**e, 6*e
        b = n-m
        costs = 2*np.log(np.log(n))+np.log(16)*np.r_[m,1:m]
        reps = 64 if full else 5
        results = []
        rank = int((n-1)*0.95)
        ks = [0, rank, rank+1, n-1]
        same = 0
        for it in range(reps):
            after = -rng.gumbel(size=n)
            after[0] += costs[0]
            after[b+1:] += costs[1:]
            before = after.copy()
            before[0],before[1] = before[1],before[0]
            first, i = r.run(before,[3],arg=True,old=True)
            second, j = r.run(after,[3],arg=True,old=True)
            mapped = np.where(j[:3]<2,1-j[:3],j[:3])
            assert np.array_equal(np.sort(i[:3]),np.sort(mapped))
            same += 1
            med0, u = r.run(before,r.med(n))
            med1, v = r.run(after,r.med(n))
            assert np.array_equal(u[n//2-1:n//2+1],v[n//2-1:n//2+1])
            # Relabel positions 0, 1, 2 cyclically in both layouts.
            # The exceptional record now moves from 2 to 1.
            qa, qb = after.copy(), before.copy()
            qa[:3], qb[:3] = after[[2,0,1]], before[[2,0,1]]
            q0, u = r.run(qb,ks)
            q1, v = r.run(qa,ks)
            assert np.array_equal(u[rank:rank+2],v[rank:rank+2])
            if it == 0:
                assert np.array_equal(np.partition(qa,ks),v)
                assert np.array_equal(np.partition(qb,ks),u)
                assert np.quantile(qa,0.95) == np.percentile(qb,95)
                assert np.median(before) == np.median(after)
                assert np.array_equal(np.sort(i[:3]),np.sort(np.argsort(before)[:3]))
            results.append([first,second,med0,med1,q0,q1])
        out.writerow([n,m,reps,*(np.mean(results,axis=0)/n),same])
        sys.stdout.flush()

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    with tempfile.TemporaryDirectory() as tmp:
        r.measure = r.build(tmp)
        measure(parser.parse_args().full)
