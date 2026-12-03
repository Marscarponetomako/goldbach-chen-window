"""Rational upper sum for the third-prefix loss using an even-parity test sequence."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial

from check_chen_refined import budget, ceil_grid, log_bounds
from check_tail_crossings import (
    certificate, four_prime_box, remaining_majorant_floor, small_fourth_certificate,
)


def stem_integral():
    # Coordinates are log(p)/log(N), represented in millionths.
    k,b,q,cap,c = 91000,325000,435625,435100,490000
    edges = [50]
    while edges[-1] < k:
        edges.append(min(k,(5*edges[-1]+3)//4))
    widths = [log_bounds(Q(y,x))[1] for x,y in zip(edges,edges[1:])]
    scale = 10**8
    total = 0
    for i,j,l in combinations_with_replacement(range(len(widths)),3):
        lo = edges[i]+edges[j]+edges[l]
        hi = edges[i+1]+edges[j+1]+edges[l+1]
        t = min(b,cap-lo,c-3*edges[l],c-edges[l]-edges[j]-3*edges[i])
        if t <= k:
            continue
        assert q > hi
        ratio = Q(t*(q-lo-k), k*max(q-cap,q-hi-t))
        assert ratio >= 1
        integral = 10**6*log_bounds(ratio)[1]/(q-hi)
        multiplicity = 6 if i == l else 2 if i == j or j == l else 1
        total += ceil_grid(integral*widths[i]*widths[j]*widths[l]/multiplicity,scale)
    return Q(total,scale)


def dickman_upper(u):
    mesh, scale = 2048,10**24
    past = [scale]*(mesh+1)
    rolling = mesh*scale
    for i in range(mesh+1,int(u*mesh)+1):
        new = (rolling+i-1)//i
        past.append(new)
        rolling += new-past[i-mesh]
    return Q(past[-1],scale)


def upper_mean_factor():
    # gamma >= H_1024 - log(1025). Certify exp(-gamma)/2 < 281/1000.
    constant = Q(281,1000)
    low = sum(Q(1,i) for i in range(1,1025))-log_bounds(Q(1025))[1]
    assert sum(low**j/factorial(j) for j in range(9)) > 1/(2*constant)
    mesh, scale = 256, 10**12
    heights = []
    cumulative = [0]
    for j in range(1,2*mesh+1):
        s = 2+Q(j,mesh)
        heights.append(ceil_grid(log_bounds(s-1)[1]/s,scale))
        cumulative.append(cumulative[-1]+heights[-1])
    assert heights == sorted(heights) and heights[-1] < scale*constant

    def mean(stop):
        if stop <= 2:
            return Q(heights[0],scale)
        length = min(stop,4)-2
        index = int(length*mesh)
        area = Q(cumulative[index],mesh*scale)
        if index < len(heights):
            area += (length-Q(index,mesh))*heights[index]/scale
        area += max(0,stop-4)*constant
        return area/(stop-2)
    return mean


def debit(c, b, cap, n=384):
    mean = upper_mean_factor()
    start = (9*cap-7*c)/2
    dt = (b-start)/n
    total = 0
    scale = 10**12
    for i in range(n):
        left = start+i*dt
        right = left+dt
        u = (c-right)/3
        g = cap-(2*c+right)/3
        hlo, hhi = (left-start)/3,(right-start)/3
        for j in range(n):
            slo, shi = Q(j,n),Q(j+1,n)
            lower = g+hlo*slo
            denom = left*u*(u*u-(hhi*shi)**2)*lower
            assert denom > 0
            upper = hhi**3*shi*(1-slo)/denom*mean((c-cap)/lower)
            total += ceil_grid(upper,scale)
    return dt*total/(n*scale)


if __name__ == '__main__':
    k,b,c,cap = Q(91,1000),Q(13,40),Q(49,100),Q(4351,10000)
    loss = debit(c,b,cap)
    two = budget(k,b,c,8192,lower_level=Q(871,2000))[-1]-loss
    one = budget(k,b,c,8192)[-1]-loss
    print("loss",float(loss),"old marked tail",float(two),"combined tail",float(one))
    assert two > Q(2038503,10**8) and one > Q(3568032,10**8)
    q,theta = Q(697,1600),Q(697,800)
    bridge = 2*theta/(theta-c)
    stretch = 1+(c-q)/(q-k)
    jbound = stem_integral()
    extra = jbound*(dickman_upper(Q(7))+bridge/stretch*dickman_upper(8*stretch-1))
    families = small_fourth_certificate()+extra+certificate(Q(11,10))+four_prime_box()
    print("stem integral",float(jbound),"three-prime debit",float(extra))
    print("families",float(families),"outside margin",float(two-families))
    assert families < Q(2436057,10**9) and two-families > Q(1794897,10**8)
    gamma_upper = sum(Q(1,i) for i in range(1,1025))-log_bounds(Q(1024))[0]
    assert gamma_upper < log_bounds((bridge-1)/2)[0]
    _, old_floor = remaining_majorant_floor()
    assert 2*old_floor > Q(36282,10**6)
    print("pointwise majorant floor",float(2*old_floor))
