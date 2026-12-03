# -*- coding: utf-8 -*-
"""main/M36 — 口径统一审计 + c 扫描（Codex 约定）。

口径（check_tail_parity_debit.py:112-116 与 §19 行 173 逐字）：
    扣项系数 = (K-1)e^{-gamma}/2 ，且 (K-1)e^{-gamma}/2 > 1 被断言
    Sigma'' = remaining_majorant_floor()  （13086 格）
    13086 格扣项 = (K-1)e^{-gamma}/2 * Sigma'' > 0.036282
M30/M35 的 true_floor 用 (K-1)e^{-gamma}（无 1/2）⟹ 是 Codex 约定的 2 倍。
本脚本统一用 Codex 约定 floor = (K-1)e^{-gamma}/2 * Sigma ，并扫 c。

同时：按 t（= log ell / log N）分箱，用差分数组 O(1)/格，定位 BFI 可覆盖份额。
"""
import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, r"C:\Users\21790\Documents\Codex\2026-12-01\ni\outputs")
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor as mfloor, factorial, prod
from check_chen_refined import budget, ceil_grid, log_bounds
from check_tail_parity_debit import upper_mean_factor, dickman_upper
from check_tail_crossings import remaining_majorant_floor

OUT = []
def say(s=""):
    OUT.append(s); print(s)

theta = Q(697, 800)
q0 = theta / 2
BV = Q(871, 2000)
EGAM = Q(5614, 10000)
BOX = [(314, 318), (44, 48), (31, 35), (22, 26), (14, 19)]
GEO_RATIO = Q(218, 100)
C_BFI = theta * Q(4, 7)


def sigma(c, cap, k, b, geo=True, rho=Q(101, 100), h=Q(1, 4), step=2, tbins=None):
    """E_8 区的 Sigma = Sum_cells 16000*(Sum_t 1/(t+2))*hj/((x1+2)(x2+2)(x3+2)(x4+hj)^2)。"""
    c1000 = c * 1000
    cap1000 = cap * 1000
    q1000 = q0 * 1000
    tlo, thi = ceil(k * 1000), mfloor(b * 1000)
    xhi = mfloor(k * 1000)
    ts = list(range(tlo, thi, step))
    if not ts:
        return Q(0), None
    pre = [Q(0)]
    for t in ts:
        pre.append(pre[-1] + Q(1, t + 2))

    def tsum(ta, tb):
        ia = max(tlo, ta); ib = min(thi - step, tb)
        if ib < ia:
            return Q(0)
        ia = tlo + ((ia - tlo + step - 1) // step) * step
        if ib < ia:
            return Q(0)
        return pre[(ib - tlo) // step + 1] - pre[(ia - tlo) // step]

    x4lo = (q0 - cap) * 1000
    if x4lo <= 0:
        return Q(0), None
    total = Q(0)
    diff = None
    if tbins is not None:
        diff = [Q(0)] * (thi + 2)
    for a1, a2, a3 in combinations(range(2, xhi, step), 3):
        x1, x2, x3 = a3, a2, a1
        if x4lo >= x3:
            continue
        x4 = x4lo
        while x4 < x3:
            hj = x4 * (rho - 1) if geo else h
            if 10 * x1 <= 11 * (x4 + hj):
                x4 = x4 * rho if geo else x4 + h
                continue
            lo_t = max(tlo, mfloor(q1000 - x1 - x2 - x3 - x4) + 1)
            hi_t = min(thi - step, mfloor(cap1000 - x1 - x2 - x3),
                       mfloor(c1000 - 3 * x1), mfloor(c1000 - x1 - x2 - 3 * x3))
            if hi_t >= lo_t:
                if (BOX[1][0] < x1 < BOX[1][1]) and (BOX[2][0] < x2 < BOX[2][1]) and \
                   (BOX[3][0] < x3 < BOX[3][1]) and (BOX[4][0] < x4 < BOX[4][1]):
                    s = tsum(lo_t, min(hi_t, BOX[0][0])) + tsum(max(lo_t, BOX[0][1] + 1), hi_t)
                else:
                    s = tsum(lo_t, hi_t)
                if s != 0:
                    contrib = s * Q(16000) * hj / ((x1 + step) * (x2 + step) * (x3 + step) * (x4 + hj) ** 2)
                    total += contrib
                    if diff is not None:
                        w = Q(16000) * hj / ((x1 + step) * (x2 + step) * (x3 + step) * (x4 + hj) ** 2)
                        diff[lo_t] += w
                        diff[hi_t + 1] -= w
            x4 = x4 * rho if geo else x4 + h
    thist = None
    if diff is not None:
        run = Q(0)
        thist = {}
        for t in range(tlo, thi):
            run += diff[t]
            if run != 0:
                thist[t] = run / (t + 2)
    return total, thist


def families_cost(c, cap, k, b, rho, s_par):
    """三族总代价（Codex §18/§19 的四个证书）。"""
    bridge = 2 * theta / (theta - c)
    # 第一族 small_fourth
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
    # 第二族 certificate(a=11/10)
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
    # 第三族 four_prime_box
    vmax = Q(sum(hi for lo, hi in BOX), 1000)
    bmass = prod(log_bounds(Q(hi, lo))[1] for lo, hi in BOX)
    box = (bridge - 1) * bmass / min(c - vmax, 3 * Q(14, 1000))
    # 新第一族 stem_integral
    kk, bb, qq, cp, cc = [int(x * 10**6) for x in (k, b, q0, cap, c)]
    edges = [50]
    while edges[-1] < kk:
        edges.append(min(kk, (5 * edges[-1] + 3) // 4))
    widths = [log_bounds(Q(y, x))[1] for x, y in zip(edges, edges[1:])]
    sc = 10**8
    tot = 0
    from itertools import combinations_with_replacement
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
    return sf, extra, cert, box, sf + extra + cert + box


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


say("=== M36.0 口径核验：Codex 13086 格 Sigma'' ===")
cells, sig2 = remaining_majorant_floor()
say("  remaining_majorant_floor(): cells = %d  Sigma'' = %.8f" % (cells, float(sig2)))
say("  §19 断言 2*Sigma'' > 0.036282 ：2*Sigma'' = %.8f  ->  %s"
    % (float(2 * sig2), "PASS" if 2 * sig2 > Q(36282, 10**6) else "FAIL"))
bridge49 = 2 * theta / (theta - Q(49, 100))
coef49 = (bridge49 - 1) * EGAM / 2
say("  c=0.49: K-1 = %.6f  系数 (K-1)e^{-gamma}/2 = %.6f  (>1 : %s)"
    % (float(bridge49 - 1), float(coef49), "YES" if coef49 > 1 else "NO"))
say("  13086 格 Codex 扣项 = 系数*Sigma'' = %.8f" % float(coef49 * sig2))
say("  M30/M35 用 (K-1)e^{-gamma} = 系数*2 ⟹ 同一 Sigma 给 2 倍扣项（口径差 2 倍，已确认）")
say()

say("=== M36.1 几何 vs 等距（同一参数组，验证 GEO_RATIO=2.18）===")
c = C_BFI
k = Q(9517, 100000)
b = Q(311, 1000)
s_par = Q(13, 1)
gap = q0 - (2 * c + b) / 3
rho = gap / (s_par + 1) * Q(99, 100)
cap = (2 * c + b) / 3 + rho * Q(101, 100)
t0 = time.time()
sg, th = sigma(c, cap, k, b, geo=True, tbins=True)
t1 = time.time()
se, _ = sigma(c, cap, k, b, geo=False)
t2 = time.time()
bridge = 2 * theta / (theta - c)
coef = (bridge - 1) * EGAM / 2
say("  参数 c=%.10f k=%.5f b=%.3f cap=%.9f  (q0-cap=%.9f)"
    % (float(c), float(k), float(b), float(cap), float(q0 - cap)))
say("  Sigma_geo = %.8f  (%.0fs)   Sigma_eq = %.8f  (%.0fs)   比值 = %.6f"
    % (float(sg), t1 - t0, float(se), t2 - t1, float(sg / se) if se else 0))
say("  floor_geo(Codex 约定) = 系数*Sigma_geo = %.8f" % float(coef * sg))
say("  floor_eq(Codex 约定)  = 系数*Sigma_eq  = %.8f" % float(coef * se))
say("  M30 的 true_floor = (K-1)e^{-gamma}*Sigma = 2*floor_geo = %.8f" % float(2 * coef * sg))
say()

say("=== M36.2 按 t 的分布（R1 参数组）===")
tot_t = sum(th.values())
say("  %-14s %-14s %-10s %s" % ("t 区间", "贡献(Codex)", "占比", "累积"))
edges_t = [0.09517, 0.12, 0.15, 0.18, 0.20, 0.22, 0.24, 0.2489, 0.261375, 0.28, 0.30, 0.311]
acc = Q(0)
for i in range(len(edges_t) - 1):
    lo, hi = edges_t[i] * 1000, edges_t[i + 1] * 1000
    val = sum(v for t, v in th.items() if lo <= t < hi)
    acc += val
    say("  [%.5f, %.5f) %-14.8f %-10.4f %.4f"
        % (edges_t[i], edges_t[i + 1], float(coef * val),
           float(val / tot_t) if tot_t else 0, float(acc / tot_t) if tot_t else 0))
say("  合计 %.8f  （t 下界 = ceil(k*1000) = %d，上界 = floor(b*1000) = %d）"
    % (float(coef * tot_t), ceil(k * 1000), mfloor(b * 1000)))
say("  BFI 覆盖判据 ell <= T^{4/7}/2 = N^{%.6f} ⟹ t <= %.6f"
    % (float(2 * theta / 7), float(2 * theta / 7)))
cov = sum(v for t, v in th.items() if t <= 2 * theta / 7 * 1000)
say("  t <= 2*theta/7 的份额 = %.6f  ⟹ 残余 floor = %.8f"
    % (float(cov / tot_t) if tot_t else 0, float(coef * (tot_t - cov))))
say()

say("=== M36.3 扫 c（Codex 约定，k/b/alpha 随 c 取 M30 的可行值）===")
say("  %-10s %-8s %-8s %-12s %-12s %-12s %-12s %s"
    % ("c", "k", "b", "预算", "三族", "floor", "缺口", "备注"))
rows = []
for c_ in (Q(46, 100), Q(47, 100), Q(48, 100), Q(485, 1000), Q(49, 100),
           Q(495, 1000), C_BFI):
    k_ = Q(9517, 100000)
    b_ = Q(311, 1000)
    gap_ = q0 - (2 * c_ + b_) / 3
    if gap_ <= 0:
        say("  %-10.6f : (2c+b)/3 >= q0，不可行" % float(c_)); continue
    rho_ = gap_ / (s_par + 1) * Q(99, 100)
    cap_ = (2 * c_ + b_) / 3 + rho_ * Q(101, 100)
    if not ((2 * c_ + b_) / 3 + rho_ < cap_ < q0):
        say("  %-10.6f : alpha 不可行" % float(c_)); continue
    try:
        fc = families_cost(c_, cap_, k_, b_, rho_, s_par)
        if fc is None:
            say("  %-10.6f : s<=2" % float(c_)); continue
        two = budget(k_, b_, c_, 4096, lower_level=BV)[-1] - debit(c_, b_, cap_, 128)
        fam = fc[4]
    except AssertionError as e:
        say("  %-10.6f : 断言 %s" % (float(c_), e)); continue
    se_, _ = sigma(c_, cap_, k_, b_, geo=False)
    br_ = 2 * theta / (theta - c_)
    cf_ = (br_ - 1) * EGAM / 2
    fl_ = cf_ * se_ * GEO_RATIO
    bud = two - fam
    ratio = float(fl_ / bud) if bud > 0 else None
    say("  %-10.6f %-8.5f %-8.3f %-12.8f %-12.8f %-12.8f %-12s %s"
        % (float(c_), float(k_), float(b_), float(bud), float(fam), float(fl_),
           ("%.4f 倍" % ratio) if ratio else "预算<=0", ""))
    rows.append((float(c_), float(bud), float(fl_), ratio))
say()
say("=== M36.4 最优 c ===")
ok = [r for r in rows if r[3]]
if ok:
    best = min(ok, key=lambda r: r[3])
    say("  最小缺口 %.4f 倍：c = %.6f  预算 = %.8f  floor = %.8f" % (best[3], best[0], best[1], best[2]))
    say("  floor 随 c 单调增（K-1 = (theta+c)/(theta-c) 与区域同时增），预算随 c 增。")
    say("  ⟹ 比值最小的 c 在小端；需与 M11/M12 的 c 下限一起判。")
else:
    say("  无可行行")

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M36_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M36_out.txt")
