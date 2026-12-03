# -*- coding: utf-8 -*-
"""main/M49 — 第 2、3 项：debit 与三族代价在可变水平下的精确增益。

M46-B 已定方向：c(t) < c（t > t0）使删去区域与三族区域收缩 ⟹ 代价减小 ⟹ 预算增大。
本脚本把 debit 的被积函数里的 c 换成 c(t)，并对三族用 c(t) 重算区域上界。

debit（check_tail_parity_debit.debit）的结构：
  start = (9cap − 7c)/2 ；dt = (b − start)/n
  u = (c − right)/3 ；g = cap − (2c + right)/3 ；hlo,hhi = (left−start)/3,(right−start)/3
  lower = g + hlo*slo ；denom = left*u*(u² − (hhi*shi)²)*lower
  upper = hhi³*shi*(1−slo)/denom * mean((c − cap)/lower)
变量版：把 c 换成 c(right)（该 t 处的水平）。
"""
import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, r"C:\Users\21790\Documents\Codex\2026-12-01\ni\outputs")
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil, floor as mfloor, log, factorial, prod
from check_chen_refined import budget, ceil_grid, log_bounds
from check_tail_parity_debit import upper_mean_factor, dickman_upper

OUT = []
def say(s=""):
    OUT.append(s); print(s)

theta = Q(697, 800)
q0 = theta / 2
BV = Q(871, 2000)
EGAM = Q(5614, 10000)
BOX = [(314, 318), (44, 48), (31, 35), (22, 26), (14, 19)]
S_PAR = Q(13, 1)
ETA = float(theta)


def c_of_t(c, t):
    """可变水平 c(t)。"""
    t0 = 2 * ETA - 3 * float(c)
    return float(c) if t <= t0 else (2 * ETA - t) / 3.0


def debit(c, b, cap, n=128, var=False):
    mean = upper_mean_factor()
    start = (9 * cap - 7 * c) / 2
    dt = (b - start) / n
    total = 0
    scale = 10**12
    for i in range(n):
        left = start + i * dt
        right = left + dt
        cl = c_of_t(c, float(right)) if var else float(c)
        cq = Q(int(round(cl * 10**9)), 10**9)
        u = (cq - right) / 3
        g = cap - (2 * cq + right) / 3
        hlo, hhi = (left - start) / 3, (right - start) / 3
        if u <= 0 or g <= 0:
            continue
        for j in range(n):
            slo, shi = Q(j, n), Q(j + 1, n)
            lower = g + hlo * slo
            denom = left * u * (u * u - (hhi * shi) ** 2) * lower
            if denom <= 0:
                continue
            upper = hhi**3 * shi * (1 - slo) / denom * mean((cq - cap) / lower)
            total += ceil_grid(upper, scale)
    return dt * total / (n * scale)


def families_cost(c, cap, k, b, rho, var=False):
    bridge = 2 * theta / (theta - c)
    s = (q0 - cap) / rho
    mesh, scale = 2048, 10**24
    stop = int((s - 1) * mesh)
    if stop <= mesh:
        return None
    samples = [scale] * (mesh + 1)
    rolling = mesh * scale
    for i in range(mesh + 1, stop + 1):
        upper = (rolling + i - 1) // i
        samples.append(upper)
        rolling += upper - samples[i - mesh]
    mark = log_bounds(b / k)[1]
    primes = log_bounds(k / rho)[1]
    mass = mark * sum(primes**j / factorial(j) for j in range(4))
    sf = (bridge - 1) * mass * Q(samples[-1], scale) / (rho * s)

    def primitive_increment(level, lo, hi):
        ratio = hi * (level - lo) / (lo * (level - hi))
        return tuple(x / level for x in log_bounds(ratio))

    def integral_upper(j, a):
        n = j + 1 + j % 2
        slope = n - j * a
        intercept = j * a * c - n * q0
        lo, hi = k, b
        if slope > 0:
            lo = max(lo, -intercept / slope)
        elif slope < 0:
            hi = min(hi, -intercept / slope)
        elif intercept <= 0:
            return Q(0)
        if hi <= lo:
            return Q(0)
        return j * a * primitive_increment(q0, lo, hi)[1] - n * primitive_increment(c, lo, hi)[0]
    v = log_bounds(Q(11, 10))[1]
    cert = Q(0)
    for j in range(4, 9):
        factor = bridge / 2 if j % 2 else bridge - 1
        cert += factor * v**(j - 1) / factorial(j - 1) * integral_upper(j, Q(11, 10))
    cert += 900 * v**8 / factorial(8) * Q(50, 49)
    vmax = Q(sum(hi for lo, hi in BOX), 1000)
    bmass = prod(log_bounds(Q(hi, lo))[1] for lo, hi in BOX)
    box = (bridge - 1) * bmass / min(c - vmax, 3 * Q(14, 1000))
    kk, bb, qq, cp = [int(x * 10**6) for x in (k, b, q0, cap)]
    edges = [50]
    while edges[-1] < kk:
        edges.append(min(kk, (5 * edges[-1] + 3) // 4))
    widths = [log_bounds(Q(y, x))[1] for x, y in zip(edges, edges[1:])]
    sc = 10**8
    tot = 0
    for i, j, l in combinations_with_replacement(range(len(widths)), 3):
        lo = edges[i] + edges[j] + edges[l]
        hi = edges[i + 1] + edges[j + 1] + edges[l + 1]
        # 变量水平：该 t 处的 c(t)
        tt = min(bb, cp - lo)
        if var:
            cc = int(c_of_t(c, tt / 10**6) * 10**6)
        else:
            cc = int(c * 10**6)
        t = min(bb, cp - lo, cc - 3 * edges[l], cc - edges[l] - edges[j] - 3 * edges[i])
        if t <= kk:
            continue
        if qq <= hi:
            continue
        ratio = Q(t * (qq - lo - kk), kk * max(qq - cp, qq - hi - t))
        if ratio < 1:
            continue
        integral = 10**6 * log_bounds(ratio)[1] / (qq - hi)
        mult = 6 if i == l else 2 if (i == j or j == l) else 1
        tot += ceil_grid(integral * widths[i] * widths[j] * widths[l] / mult, sc)
    jb = Q(tot, sc)
    stretch = 1 + (c - q0) / (q0 - k)
    extra = jb * (dickman_upper(Q(7)) + bridge / stretch * dickman_upper(8 * stretch - 1))
    return sf + extra + cert + box


def delta_logterm(c, k, b, n=4000):
    cf = float(c); kf = float(k); bf = float(b)
    t0 = 2 * ETA - 3 * cf
    if t0 >= bf:
        return Q(0), t0
    lo = max(t0, kf)
    dt = (bf - lo) / n
    tot = 0.0
    for i in range(n):
        t = lo + (i + 0.5) * dt
        ct = (2 * ETA - t) / 3.0
        if ct <= t:
            continue
        g_var = (1.0 / ct) * (1.0 / (ct - t) + 1.0 / t)
        g_uni = (1.0 / cf) * (1.0 / (cf - t) + 1.0 / t)
        tot += (g_var - g_uni) * dt
    return Q(-int(round(tot * 10 ** 12)), 10 ** 12), t0


say("=== M49.0 debit 与三族在可变水平下的增益 ===")
say("  %-10s %-8s %-11s %-11s %-11s %-11s %-11s %-11s %s"
    % ("c", "b", "debit均匀", "debit可变", "三族均匀", "三族可变", "预算均匀", "预算可变", "增益"))
rows = []
for c_ in (Q(497857, 1000000),):
    for b_ in (Q(311, 1000), Q(305, 1000), Q(303, 1000)):
        k_ = Q(9517, 100000)
        gap_ = q0 - (2 * c_ + b_) / 3
        rho_ = gap_ / (S_PAR + 1) * Q(99, 100)
        cap_ = (2 * c_ + b_) / 3 + rho_ * Q(101, 100)
        t0 = time.time()
        d_u = debit(c_, b_, cap_, 128, var=False)
        d_v = debit(c_, b_, cap_, 128, var=True)
        f_u = families_cost(c_, cap_, k_, b_, rho_, var=False)
        f_v = families_cost(c_, cap_, k_, b_, rho_, var=True)
        main = budget(k_, b_, c_, 4096, lower_level=BV)[-1]
        dl, tt0 = delta_logterm(c_, k_, b_)
        bud_u = main - d_u - f_u
        bud_v = main + dl - d_v - f_v
        say("  %-10.6f %-8.4f %-11.8f %-11.8f %-11.8f %-11.8f %-11.8f %-11.8f %s"
            % (float(c_), float(b_), float(d_u), float(d_v), float(f_u), float(f_v),
               float(bud_u), float(bud_v), "%.8f (%.0fs)" % (float(bud_v - bud_u), time.time() - t0)))
        rows.append((float(c_), float(b_), float(bud_u), float(bud_v)))
say()
say("=== M49.1 结论 ===")
if rows:
    best = max(rows, key=lambda r: r[3])
    say("  可变水平预算最大值 %.8f U：c=%.6f b=%.4f（均匀 %.8f，增益 %.8f）"
        % (best[3], best[0], best[1], best[2], best[3] - best[2]))
    say("  对照 M45（只算 Δlogterm）：c=0.497857 b=0.311 预算 0.01458102U")
    say("  ⟹ 第 2、3 项的增益把预算从 0.01458102U 抬到 %.8fU" % best[3])

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M49_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M49_out.txt")
