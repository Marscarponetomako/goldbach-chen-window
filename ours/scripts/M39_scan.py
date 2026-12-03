# -*- coding: utf-8 -*-
"""main/M39 — 扫 (c, k, b)：floor 集中在 t∈[0.28,0.311)，而 b >= (1-k)/3。
压低 b 同时（a）削掉大 t 格（floor 降）（b）抬高主项 a（预算升）——两条同向。
统一 Codex 约定：floor = (K-1)e^{-γ}/2 * Sigma，4 维闭式 x4 积分（F≡1 与 F(s') 两种）。
"""
import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, r"C:\Users\21790\Documents\Codex\2026-12-01\ni\outputs")
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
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
C_BFI = theta * Q(4, 7)
S_PAR = Q(13, 1)

# ---------------- 线性筛 F / G ----------------
EG = 1.7810724179901979852365
SMAX = 400.0
HM = 2000
H = 1.0 / HM
NH = int(round((SMAX - 1.0) / H))
Ffull = [0.0] * (NH + 1); ffull = [0.0] * (NH + 1)
Aarr = [0.0] * (NH + 1); Barr = [0.0] * (NH + 1); G = [0.0] * (NH + 1)
for j in range(NH + 1):
    s = 1.0 + j * H
    if s <= 3.0:
        Fj = 2 * EG / s
        fj = (2 * EG * log(s - 1.0) / s) if s > 1.0 else 0.0
    else:
        Fj = (2 * EG + Aarr[j - HM]) / s
        fj = (2 * EG * log(2.0) + Barr[j - HM]) / s
    Ffull[j] = Fj; ffull[j] = fj
    if j > 0:
        G[j] = G[j - 1] + 0.5 * (Ffull[j - 1] + Fj) * H
        if s > 2.0:
            Aarr[j] = Aarr[j - 1] + 0.5 * (ffull[j - 1] + fj) * H
            Barr[j] = Barr[j - 1] + 0.5 * (Ffull[j - 1] + Fj) * H


def G_lin(S):
    if S <= 1.0:
        return 0.0
    if S >= SMAX:
        return G[NH]
    x = (S - 1.0) / H
    i = int(x)
    if i >= NH:
        return G[NH]
    fr = x - i
    return G[i] * (1 - fr) + G[i + 1] * fr


def sigma4(c, cap, k, b, step=2):
    """返回 (Sigma_floor, Sigma_exact)；x4 积分闭式，4 维网格。"""
    q1000 = q0 * 1000; c1000 = c * 1000; cap1000 = cap * 1000
    tlo, thi = ceil(k * 1000), mfloor(b * 1000)
    xhi = mfloor(k * 1000)
    sf = Q(0); se = Q(0)
    for a1, a2, a3 in combinations(range(2, xhi, step), 3):
        x1, x2, x3 = a3, a2, a1
        x4hi = min(Q(x3), Q(10 * x1, 11))
        for t in range(tlo, thi, step):
            v = Q(t + x1 + x2 + x3)
            if v > cap1000:
                continue
            if Q(3 * x1) > c1000 - Q(t):
                continue
            if Q(x1 + x2 + 3 * x3) > c1000 - Q(t):
                continue
            w = q1000 - v
            if w <= 0:
                continue
            cv = c1000 - v
            half = cv / 2
            base = Q(16000) / (Q(t + 2) * Q(x1 + 2) * Q(x2 + 2) * Q(x3 + 2))
            segs = [(w, x4hi)]
            if (BOX[1][0] < x1 < BOX[1][1]) and (BOX[2][0] < x2 < BOX[2][1]) and \
               (BOX[3][0] < x3 < BOX[3][1]) and (BOX[0][0] < t < BOX[0][1]):
                blo, bhi = Q(BOX[4][0]), Q(BOX[4][1])
                segs = []
                if blo > w:
                    segs.append((w, min(blo, x4hi)))
                if bhi < x4hi:
                    segs.append((max(bhi, w), x4hi))
            for (lo, hi) in segs:
                if hi <= lo:
                    continue
                sf += base * (Q(1) / lo - Q(1) / hi)
                hi1 = min(hi, half)
                if hi1 > lo:
                    smax = float(cv) / float(lo) - 1.0
                    smin = max(float(cv) / float(hi1) - 1.0, 1.0)
                    if smax > smin:
                        se += base * Q(int(round((G_lin(smax) - G_lin(smin)) * 10 ** 12)), 10 ** 12) / cv
    return sf, se


def debit(c, b, cap, n=128):
    mean = upper_mean_factor()
    start = (9 * cap - 7 * c) / 2
    dt = (b - start) / n
    total = 0
    scale = 10**12
    for i in range(n):
        left = start + i * dt
        right = left + dt
        u = (c - right) / 3
        g = cap - (2 * c + right) / 3
        hlo, hhi = (left - start) / 3, (right - start) / 3
        for j in range(n):
            slo, shi = Q(j, n), Q(j + 1, n)
            lower = g + hlo * slo
            denom = left * u * (u * u - (hhi * shi) ** 2) * lower
            assert denom > 0
            upper = hhi**3 * shi * (1 - slo) / denom * mean((c - cap) / lower)
            total += ceil_grid(upper, scale)
    return dt * total / (n * scale)


def families_cost(c, cap, k, b, rho):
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
    kk, bb, qq, cp, cc = [int(x * 10**6) for x in (k, b, q0, cap, c)]
    edges = [50]
    while edges[-1] < kk:
        edges.append(min(kk, (5 * edges[-1] + 3) // 4))
    widths = [log_bounds(Q(y, x))[1] for x, y in zip(edges, edges[1:])]
    sc = 10**8
    tot = 0
    for i, j, l in combinations_with_replacement(range(len(widths)), 3):
        lo = edges[i] + edges[j] + edges[l]
        hi = edges[i + 1] + edges[j + 1] + edges[l + 1]
        t = min(bb, cp - lo, cc - 3 * edges[l], cc - edges[l] - edges[j] - 3 * edges[i])
        if t <= kk:
            continue
        assert qq > hi
        ratio = Q(t * (qq - lo - kk), kk * max(qq - cp, qq - hi - t))
        assert ratio >= 1
        integral = 10**6 * log_bounds(ratio)[1] / (qq - hi)
        mult = 6 if i == l else 2 if (i == j or j == l) else 1
        tot += ceil_grid(integral * widths[i] * widths[j] * widths[l] / mult, sc)
    jb = Q(tot, sc)
    stretch = 1 + (c - q0) / (q0 - k)
    extra = jb * (dickman_upper(Q(7)) + bridge / stretch * dickman_upper(8 * stretch - 1))
    return sf + extra + cert + box


say("=== M39.0 扫 (c, k, b)：统一 Codex 约定 floor = (K-1)e^{-γ}/2 * Sigma ===")
say("  %-10s %-8s %-8s %-11s %-11s %-11s %-11s %-11s %s"
    % ("c", "k", "b", "预算", "三族", "floor(F=1)", "floor(F(s'))", "缺口(F=1)", "备注"))
rows = []
GRID = []
for c_ in (C_BFI, Q(504917, 1000000)):
    for k_ in (Q(9517, 100000), Q(10, 100), Q(105, 1000), Q(11, 100)):
        for b_ in (Q(311, 1000), Q(305, 1000), Q(3017, 10000), Q(30, 100)):
            GRID.append((c_, k_, b_))
for (c_, k_, b_) in GRID:
    if k_ + 3 * b_ <= 1:
        say("  %-10.6f %-8.5f %-8.4f : k+3b <= 1" % (float(c_), float(k_), float(b_)))
        continue
    gap_ = q0 - (2 * c_ + b_) / 3
    if gap_ <= 0:
        say("  %-10.6f %-8.5f %-8.4f : (2c+b)/3 >= q0" % (float(c_), float(k_), float(b_)))
        continue
    rho_ = gap_ / (S_PAR + 1) * Q(99, 100)
    cap_ = (2 * c_ + b_) / 3 + rho_ * Q(101, 100)
    if not ((2 * c_ + b_) / 3 + rho_ < cap_ < q0):
        say("  %-10.6f %-8.5f %-8.4f : alpha 不可行" % (float(c_), float(k_), float(b_)))
        continue
    try:
        t0 = time.time()
        fam = families_cost(c_, cap_, k_, b_, rho_)
        if fam is None:
            say("  %-10.6f %-8.5f %-8.4f : s<=2" % (float(c_), float(k_), float(b_)))
            continue
        two = budget(k_, b_, c_, 4096, lower_level=BV)[-1] - debit(c_, b_, cap_, 128)
        sf_, se_ = sigma4(c_, cap_, k_, b_)
    except (AssertionError, ZeroDivisionError, ValueError) as e:
        say("  %-10.6f %-8.5f %-8.4f : 断言 %s" % (float(c_), float(k_), float(b_), str(e)[:40]))
        continue
    br_ = 2 * theta / (theta - c_)
    cf_ = (br_ - 1) * EGAM / 2
    bud = two - fam
    fl = cf_ * sf_
    fe = cf_ * se_
    ratio = float(fl / bud) if bud > 0 else None
    say("  %-10.6f %-8.5f %-8.4f %-11.8f %-11.8f %-11.8f %-11.8f %-11s %s"
        % (float(c_), float(k_), float(b_), float(bud), float(fam), float(fl), float(fe),
           ("%.4f 倍" % ratio) if ratio else "预算<=0", "(%.0fs)" % (time.time() - t0)))
    rows.append((float(c_), float(k_), float(b_), float(bud), float(fl), float(fe), ratio))

say()
say("=== M39.1 最优 ===")
ok = [r for r in rows if r[6]]
if ok:
    best = min(ok, key=lambda r: r[6])
    say("  最小缺口 %.4f 倍：c=%.6f k=%.5f b=%.4f  预算=%.8f  floor=%.8f  floor(F(s'))=%.8f"
        % (best[6], best[0], best[1], best[2], best[3], best[4], best[5]))
    say("  对照 M30/M36 基线：c=0.497857 k=0.09517 b=0.311  预算=0.07039298  floor=1.02934547  缺口 14.62 倍")
else:
    say("  无可行行")

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M39_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M39_out.txt")
