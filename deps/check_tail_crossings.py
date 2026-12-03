"""Rational upper bounds for the balanced first-crossing contribution in §18."""
from fractions import Fraction as Q
from math import factorial
from math import prod
from itertools import combinations

from check_chen_refined import log_bounds

k, b, c = Q(91, 1000), Q(13, 40), Q(49, 100)
theta = Q(697, 800)
q = theta/2
bridge = 2*theta/(theta-c)


def primitive_increment(level, lo, hi):
    ratio = hi*(level-lo)/(lo*(level-hi))
    return tuple(x/level for x in log_bounds(ratio))


def integral_upper(j, a):
    n = j + 1 + j % 2
    slope = n-j*a
    intercept = j*a*c-n*q
    lo, hi = k, b
    if slope > 0:
        lo = max(lo, -intercept/slope)
    elif slope < 0:
        hi = min(hi, -intercept/slope)
    elif intercept <= 0:
        return Q(0)
    if hi <= lo:
        return Q(0)
    return j*a*primitive_increment(q, lo, hi)[1]-n*primitive_increment(c, lo, hi)[0]


def certificate(a):
    v = log_bounds(a)[1]
    total = Q(0)
    for j in range(4, 9):
        factor = bridge/2 if j % 2 else bridge-1
        total += factor * v**(j-1)/factorial(j-1) * integral_upper(j, a)
    # Drop the negative term in the integrand for all j >= 9.
    assert (bridge-1)*a*(b-k)/(k*(q-b)) < 100
    assert Q(10,81)*v < Q(1,50)
    return total + 900*v**8/factorial(8)*Q(50,49)


def small_fourth_certificate():
    rho, alpha = Q(1,20000), Q(4351,10000)
    s = (q-alpha)/rho
    assert s == Q(21,2) and (2*c+b)/3+rho < alpha
    # u D(u) = integral_{u-1}^u D(v) dv. Left endpoints bound the
    # integral since the Dickman function is decreasing. Scale upward.
    mesh, scale = 2048, 10**24
    stop = int((s-1)*mesh)
    samples = [scale]*(mesh+1)
    rolling = mesh*scale
    for i in range(mesh+1,stop+1):
        upper = (rolling+i-1)//i
        samples.append(upper)
        rolling += upper-samples[i-mesh]
    mark = log_bounds(b/k)[1]
    primes = log_bounds(k/rho)[1]
    mass = mark*sum(primes**j/factorial(j) for j in range(4))
    return (bridge-1)*mass*Q(samples[-1],scale)/(rho*s)


def four_prime_box():
    box = [(314,318),(44,48),(31,35),(22,26),(14,19)]
    vmax = Q(sum(hi for lo,hi in box),1000)
    mass = prod(log_bounds(Q(hi,lo))[1] for lo,hi in box)
    return (bridge-1)*mass/min(c-vmax,3*Q(14,1000))


def remaining_majorant_floor():
    """Lower sum for the debit of the termwise upper estimate, not for the error."""
    scale, total, cells = 10**12, 0, 0
    for x4,x3,x2,x1 in combinations(range(14,72,2),4):
        if 10*x1 <= 11*(x4+2):
            continue
        for t in range(210,314,2):
            if t+x1+x2+x3+x4 <= 436 or t+2+3*(x1+2) >= 490:
                continue
            if t+2+x1+2+x2+2+3*(x3+2) >= 490 or t+x1+x2+x3+8 > 435:
                continue
            upper_product = (t+2)*(x1+2)*(x2+2)*(x3+2)*(x4+2)**2
            total += (scale*16000)//upper_product
            cells += 1
    return cells, Q(total,scale)


if __name__ == "__main__":
    for a, bound in [(Q(27,25),Q(52,100000)), (Q(11,10),Q(122,100000)),
                     (Q(28,25),Q(244,100000)), (Q(23,20),Q(567,100000))]:
        debit=certificate(a)
        assert debit < bound, (a,float(debit))
        print(a, float(debit), "<", bound)
    thin = small_fourth_certificate()
    both = thin + certificate(Q(11,10))
    print("small fourth",float(thin),"combined",float(both))
    assert thin < Q(161,10**6) and both < Q(1371,10**6)
    extra = four_prime_box()
    print("four-prime box",float(extra),"all three",float(both+extra))
    assert both+extra < Q(195,100000)
    cells, floor = remaining_majorant_floor()
    print("remaining majorant lower bound",cells,float(floor))
    assert cells == 13086 and floor > Q(1814,100000)
