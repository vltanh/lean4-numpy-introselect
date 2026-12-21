"""Cross-check the ordinary phase and measure complete calls over cyclic shifts."""
import csv, pathlib, sys, tempfile, argparse
import numpy as np
import reproduce as R

def instrument(directory):
    # A second build returns at the exact boundary before fallback. It uses
    # the original counter and the original call up to that boundary.
    root=pathlib.Path(directory)
    (root/'measure.cpp').write_bytes((R.ROOT/'measure.cpp').read_bytes())
    for path in R.ROOT.glob('kernel-*.inc'):
        src=path.read_text()
        needle='if (depth_limit > 0 || hh - ll < 5)'
        assert src.count(needle)==1
        (root/path.name).write_text(src.replace(needle,'if (depth_limit == 0) return 0;\n        '+needle))
    old=R.ROOT
    try:
        R.ROOT=root
        return R.build(root)
    finally:
        R.ROOT=old

def conditions(h,r,k,D):
    v=r//2
    p=r-v
    d=D-3
    e=h//2-2
    z=e-p+1
    b=max(z,(v-3)//2)
    return (D>=3 and 20<=v and p+1<e<p+v-5 and r<=h and p<k
            and k+3*d+3<=r and b+3*d<v-3
            and (2*z+1+3*d<v-3 or (v-3)//2<z))

def desc(h,r,D):
    d=D-3
    return h+3+2*r+d*(r//2)-3*d*(d-1)//2

def asc(h,r,D):
    return D*(h+3)-(r+1)*D*(D-1)//2

def cross_check(full):
    checks=[0]*5
    rng=np.random.default_rng(1597)
    sizes=([*range(80,513),1023,1024,1025,4095,4096,4097,8192] if full else [256,511,1024])
    for n in sizes:
        h=n-1
        D=2*(n.bit_length()-1)
        x=np.arange(n,dtype=np.float64)
        for r in range(1,n):
            if 2*r<=h//2 and h//2+D*(r+1)<h:
                a=np.roll(x,r)
                assert R.run(a,[h//2])[0]==asc(h,r,D)
                checks[0]+=1
            if conditions(h,r,h//2,D):
                a=np.roll(x[::-1],r)
                expected=desc(h,r,D)
                assert R.run(a,[h//2])[0]==expected
                checks[1]+=1
                rng.shuffle(a[r:])
                assert R.run(a,[h//2],arg=True)[0]==expected
                checks[2]+=1
            # The preliminary minimum scan costs n-1 calls. It leaves
            # a descending prefix of length r-2 in the suffix of size n-1.
            for idx,q in enumerate([0.5,0.95]):
                k=int(q*h)
                if conditions(h-1,r-2,k-1,D):
                    a=np.roll(x[::-1],r)
                    assert R.run(a,[0,k])[0]==h+desc(h-1,r-2,D)
                    checks[3+idx]+=1
    print('Exact-depth checks (ascending, descending, shuffled tail, q50, q95):',checks,file=sys.stderr)

def measure(full):
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['n','offsets','certified','ascending_rotation','descending_rotation',
                  'descending_95th','descending_unshifted','descending_min','descending_max'])
    for power in (range(8,15) if full else [8,10]):
        n=2**power
        x=np.arange(n,dtype=float)
        k=int((n-1)*0.95)
        data=[]
        certified=0
        for r in range(n):
            a=np.roll(x,r)
            b=np.roll(x[::-1],r)
            med,mb=R.run(b,R.med(n))
            q95,qb=R.run(b,[0,k,k+1,n-1])
            other,_=R.run(a,R.med(n))
            assert mb[n//2]==n//2 and mb[n//2-1]==n//2-1
            assert qb[k]==k and qb[k+1]==k+1
            if conditions(n-1,r,(n-1)//2,2*power):
                assert med>=desc(n-1,r,2*power)
                certified+=1
            if r in (0,1,n//2,7*n//8,n-1):
                assert R.check(b)==med and np.percentile(b,95)==(n-1)*.95
            data.append([other,med,q95])
        z=np.asarray(data)/n
        out.writerow([n,n,certified,*z.mean(axis=0),z[0,1],z[:,1].min(),z[:,1].max()])
        sys.stdout.flush()

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        R.measure=instrument(tmp)
        cross_check(args.full)
    with tempfile.TemporaryDirectory() as tmp:
        R.measure=R.build(tmp)
        measure(args.full)
