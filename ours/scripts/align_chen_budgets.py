"""Reproduce the three named budgets with the same one-sided mesh. No parameter search."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial, prod, ceil
from itertools import combinations_with_replacement
import sys
sys.dont_write_bytecode = True
project_deps = Path(__file__).resolve().parents[2] / "deps"
if not project_deps.is_dir():
    project_deps = Path(__file__).resolve().parents[1] / "outputs"
sys.path.insert(0, str(project_deps))
from check_chen_refined import budget, log_bounds, ceil_grid
from check_tail_parity_debit import debit, dickman_upper

theta = F(697,800)
q = theta/2
d = F(871,2000)
a = F(11,10)
box = ((314,318),(44,48),(31,35),(22,26),(14,19))
def families(k,b,c,cap,rho):
    K=2*theta/(theta-c)
    s=(q-cap)/rho
    assert (2*c+b)/3+rho < cap < q and s>=8
    assert rho >= F(50,10**6)
    mass=log_bounds(b/k)[1]*sum(log_bounds(k/rho)[1]**j/factorial(j) for j in range(4))
    sf=(K-1)*mass*dickman_upper(s-1)/(rho*s)
    stretch=1+(c-q)/(q-k)
    # Cover from 50 millionths, even when rho is larger. Keep all caps exact.
    edges=[F(50,10**6)]
    while edges[-1]<k:
        edges.append(min(k,F(ceil(edges[-1]*10**6*5/4),10**6)))
    widths=[log_bounds(y/x)[1] for x,y in zip(edges,edges[1:])]
    total=0
    for i,j,l in combinations_with_replacement(range(len(widths)),3):
        lo=edges[i]+edges[j]+edges[l]
        hi=edges[i+1]+edges[j+1]+edges[l+1]
        t=min(b,cap-lo,c-3*edges[l],c-edges[l]-edges[j]-3*edges[i])
        if t<=k: continue
        assert q>hi
        ratio=t*(q-lo-k)/(k*max(q-cap,q-hi-t))
        mult=6 if i==l else 2 if (i==j or j==l) else 1
        total+=ceil_grid(log_bounds(ratio)[1]/(q-hi)*widths[i]*widths[j]*widths[l]/mult,10**8)
    extra=F(total,10**8)*(dickman_upper(F(7))+K/stretch*dickman_upper(8*stretch-1))
    v=log_bounds(a)[1]
    assert (K-1)*a*(b-k)/(k*(q-b))<100 and F(10,81)*v<F(1,50)
    bal=900*v**8/factorial(8)*F(50,49)
    for j in range(4,9):
        n=j+1+j%2
        slope=n-j*a
        const=j*a*c-n*q
        lo,hi=k,b
        if slope>0: lo=max(lo,-const/slope)
        elif slope<0: hi=min(hi,-const/slope)
        elif const<=0: continue
        if hi<=lo: continue
        def inc(level,direction):
            return log_bounds(hi*(level-lo)/(lo*(level-hi)))[direction]/level
        bal+=(K/2 if j%2 else K-1)*v**(j-1)/factorial(j-1)*(j*a*inc(q,1)-n*inc(c,0))
    boxcost=(K-1)*prod(log_bounds(F(hi,lo))[1] for lo,hi in box)/min(c-F(446,1000),F(42,1000))
    return sf,extra,bal,boxcost

def row(name,k,b,c,rho,cap):
    main=budget(k,b,c,8192,lower_level=d)[-1]
    charge=debit(c,b,cap,384)
    costs=families(k,b,c,cap,rho)
    after=main-charge
    remain=after-sum(costs)
    def down(x): return (x*10**12).__floor__()/10**12
    def up(x): return ceil(x*10**12)/10**12
    print(name, 'rho',rho,'cap',cap,'main >=',down(main),'debit <=',up(charge),
          'families <=',up(sum(costs)),'after >=',down(after),'net >=',down(remain),
          'net ignoring empty box >=',down(remain+(costs[-1] if b<=F(314,1000) else 0)),flush=True)
if __name__=="__main__":
    row("section19",F(91,1000),F(325,1000),F(49,100),F(1,20000),F(4351,10000))
    for name,c,b in [("M36-0.49",F(49,100),F(311,1000)),("M42",F(697,1400),F(305,1000)),
                     ("strict-level",F(697,1400)-F(1,10000),F(305,1000))]:
        base=(2*c+b)/3
        rho=(q-base)*F(99,1400)
        row(name,F(9517,100000),b,c,rho,base+rho*F(101,100))

