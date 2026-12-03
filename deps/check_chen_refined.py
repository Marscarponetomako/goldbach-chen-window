"""Exact one-mark Chen budgets for three choices of cutoffs. Python 3, standard library."""
from fractions import Fraction as Q


def log_bounds(x):
    if x > 2:
        lo, hi = log_bounds(x/2)
        lp, hp = log_bounds(Q(2))
        return lo+lp, hi+hp
    u = (x - 1) / (x + 1)
    assert 0 <= u < 1
    past = sum(u**j / j for j in (1, 3, 5, 7, 9))
    return 2 * past, 2 * (past + u**11 / (11 * (1-u*u)))


def ceil_grid(x, scale):
    return -((-x.numerator * scale) // x.denominator)


def budget(k, b, c, steps, lower_level=None):
    scale = 10**11
    beta = Q(297, 697)
    assert 2 < c/k-1 < 5 and 3 < c/k-1
    assert 0 < c/k-4 < Q(3, 2) and (c-b)/k < 3
    assert k+3*b >= 1 and k < b <= Q(1, 3)
    logterm = log_bounds((c-k)*(c-b)/(k*b))[0]/c
    width = (c/k-4)/steps
    inner = 0
    outer = 0
    for i in range(1, steps+1):
        x = i*width
        inner += ceil_grid(log_bounds(1+x)[1]/(2+x), scale)
        s = 3+x
        coeff = (k/(c-k*s)-1/s)/c
        assert coeff >= 0
        outer += ceil_grid(coeff*width*inner/scale, scale)
    corr = width*outer/scale

    def upper_sum(lo, hi, all_large):
        if lo == hi:
            return Q(0)
        step = (hi-lo)/steps
        total = 0
        for i in range(steps):
            t = lo+i*step
            ratio = (1-2*t)/t if all_large else (1-t-b)/b
            total += ceil_grid(log_bounds(ratio)[1]/(t*(1-t)), scale)
        return step*total/scale

    one, zero = upper_sum(k, b, False), upper_sum(b, Q(1, 3), True)
    if lower_level is not None:
        d = lower_level
        assert 4 < d/k < 6 and 4 < c/k < 6
        logterm = (2/d)*log_bounds(d/k-1)[0] - log_bounds(b*(c-k)/(k*(c-b)))[1]/c
        # Lower bound the positive f correction using I(left)/s(right).
        step = (d/k-4)/steps
        inner_low = 0
        credit_grid = 0
        for i in range(steps):
            x = i*step
            integrand = step*inner_low/(scale*(3+x+step))
            credit_grid += (integrand.numerator*scale)//integrand.denominator
            value = log_bounds(1+x)[0]/(2+x)
            inner_low += (value.numerator*scale)//value.denominator
        credit = 2*step*credit_grid/(d*scale)
        # Upper bound the F correction using I(right)/[s(c-ks)].
        inner = 0
        charge = 0
        for i in range(1, steps+1):
            x = i*width
            inner += ceil_grid(log_bounds(1+x)[1]/(2+x), scale)
            s = 3+x
            charge += ceil_grid(width*inner/(scale*s*(c-k*s)), scale)
        corr = width*charge/scale-credit
    return logterm, corr, one, zero, logterm-corr-(one+2*zero)/beta


if __name__ == "__main__":
    for name, k, b, c, n, target in [
        ("original cutoff", Q(3,32), Q(1,3), Q(39,80), 2048, Q(22,1000)),
        ("shorter marked range", Q(3,32), Q(8,25), Q(39,80), 2048, Q(16,1000)),
        ("lower level", Q(23,250), Q(33,100), Q(607,1250), 16384, Q(1,5000)),
    ]:
        bounds = budget(k,b,c,n)
        print(name, *(f"{float(v):.10f}" for v in bounds), flush=True)
        print("exact margin bound", bounds[-1], flush=True)
        assert bounds[-1] > target

    for k, b, target in [(Q(9,100), Q(33,100), Q(9,1000)),
                         (Q(23,250), Q(8,25), Q(1,2000))]:
        bounds = budget(k, b, Q(39,80), 8192, lower_level=Q(871,2000))
        print("split levels", k, b, float(bounds[-1]), bounds[-1], flush=True)
        assert bounds[-1] > target
