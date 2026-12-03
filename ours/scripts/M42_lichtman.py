# -*- coding: utf-8 -*-
"""main/M42 — 用 Lichtman 2021 (arXiv:2109.02851v2) 的可变水平 θ(t₁) 重算 E_8 覆盖。

Lichtman Corollary 3.8 + Proposition 5.4（Iwaniec 良分解线性筛权 λ̃^± 的可变水平）：
    (3.14)  θ(t) = (2−t)/3  (t > 1/5)  ；  θ(t) = (1+t)/2  (t ≤ 1/5)
    (3.15)  t₁ ≤ 1/5 且 r ≥ 3： θ ≤ θ(t₁,t₂,t₃)
            := max{ (3−t₃)/5, θ(t₁), θ(t₂), θ(t₁+t₂+t₃), θ(t₁+t₂), θ(t₁+t₃), θ(t₂+t₃) }
    (5.19)  Σ_{b=p₁⋯p_r} Σ_{d=bc ≤ x^θ, c|P(p_r)} λ̃^±(d)(π(x;d,a) − π(x)/φ(d)) ≪ x/(log x)^A

我们的模数 m = ℓ·p₁p₂p₃·(p₄e)，规定素数 (ℓ,p₁,p₂,p₃) 共 r = 4 ≥ 3，余部 c = p₄e 是 p₃-光滑。
水平 θ = log(N^c)/log T = c/θ_η。覆盖判据：θ ≤ θ(t₁)（t₁ > 1/5）或 θ ≤ θ(t₁,t₂,t₃)（t₁ ≤ 1/5）。
其中 t_i = (log p_i)/(log T) = x_i/θ_η（ℓ 的指数 t/θ_η）。

本脚本：对每个 c 与 (k,b)，按上述曲线判定每格是否被覆盖，输出
    覆盖份额、残余 floor、缺口；并扫 c 找最优。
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

theta = Q(697, 800)          # θ_η = log T / log N
q0 = theta / 2
BV = Q(871, 2000)
EGAM = Q(5614, 10000)
BOX = [(314, 318), (44, 48), (31, 35), (22, 26), (14, 19)]
S_PAR = Q(13, 1)
ETA = float(theta)


def th(t):
    """Lichtman (3.14) 的 θ(t)。"""
    return (2.0 - t) / 3.0 if t > 0.2 else (1.0 + t) / 2.0


def th3(t1, t2, t3):
    """Lichtman (3.15) 的 θ(t₁,t₂,t₃)。"""
    return max((3.0 - t3) / 5.0, th(t1), th(t2), th(t1 + t2 + t3),
               th(t1 + t2), th(t1 + t3), th(t2 + t3))


def covered(t, x1, x2, level):
    """level = c/θ_η。t,x1,x2 为 log N 指数（绝对单位）。"""
    t1 = t / ETA; t2 = x1 / ETA; t3 = x2 / ETA
    if t1 > 0.2:
        return level <= th(t1)
    return level <= th3(t1, t2, t3)


def sigma4(c, cap, k, b, step=2):
    """返回 (Sigma_全部, Sigma_覆盖, Sigma_残余)。"""
    q1000 = q0 * 1000; c1000 = c * 1000; cap1000 = cap * 1000
    tlo, thi = ceil(k * 1000), mfloor(b * 1000)
    xhi = mfloor(k * 1000)
    level = float(c) / ETA
    s2 = Q(step)
    sa = Q(0); sc = Q(0)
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
            base = (s2 ** 4) * Q(1000) / (Q(t + step) * Q(x1 + step) * Q(x2 + step) * Q(x3 + step))
            segs = [(w, x4hi)]
            if (BOX[1][0] < x1 < BOX[1][1]) and (BOX[2][0] < x2 < BOX[2][1]) and \
               (BOX[3][0] < x3 < BOX[3][1]) and (BOX[0][0] < t < BOX[0][1]):
                blo, bhi = Q(BOX[4][0]), Q(BOX[4][1])
                segs = []
                if blo > w:
                    segs.append((w, min(blo, x4hi)))
                if bhi < x4hi:
                    segs.append((max(bhi, w), x4hi))
            add = Q(0)
            for (lo, hi) in segs:
                if hi <= lo:
                    continue
                add += base * (Q(1) / lo - Q(1) / hi)
            if add == 0:
                continue
            sa += add
            if covered(t / 1000.0, x1 / 1000.0, x2 / 1000.0, level):
                sc += add
    return sa, sc, sa - sc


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


say("=== M42.0 Lichtman 可变水平 θ(t₁) 的覆盖曲线 ===")
say("  θ(t) = (2−t)/3 (t>1/5) ； (1+t)/2 (t≤1/5)")
for t1 in (0.10, 0.125, 0.142857, 0.16, 0.18, 0.20, 0.25, 0.285714, 0.30, 0.35, 0.40):
    say("    t₁ = %.6f  ⟹  θ(t₁) = %.6f  ⟹  最大 c = θ_η·θ = %.6f  (t = θ_η t₁ = %.6f)"
        % (t1, th(t1), ETA * th(t1), ETA * t1))
say("  我们的 t₁ 范围 = [k/θ_η, b/θ_η] = [%.6f, %.6f]"
    % (0.09517 / ETA, 0.305 / ETA))
say()

say("=== M42.1 按可变水平重算覆盖（b=0.305, k=0.09517）===")
say("  %-10s %-9s %-11s %-11s %-11s %-11s %-11s %s"
    % ("c", "水平", "预算", "floor", "覆盖份额", "残余floor", "缺口", "备注"))
rows = []
k_ = Q(9517, 100000)
b_ = Q(305, 1000)
for c_ in (Q(48, 100), Q(485, 1000), Q(49, 100), Q(4925, 1000), Q(495, 1000), Q(497857, 1000000)):
    gap_ = q0 - (2 * c_ + b_) / 3
    if gap_ <= 0:
        continue
    rho_ = gap_ / (S_PAR + 1) * Q(99, 100)
    cap_ = (2 * c_ + b_) / 3 + rho_ * Q(101, 100)
    if not ((2 * c_ + b_) / 3 + rho_ < cap_ < q0):
        continue
    try:
        fam = families_cost(c_, cap_, k_, b_, rho_)
        if fam is None:
            continue
        two = budget(k_, b_, c_, 4096, lower_level=BV)[-1] - debit(c_, b_, cap_, 128)
        sa, sc, sr = sigma4(c_, cap_, k_, b_)
    except (AssertionError, ZeroDivisionError, ValueError) as e:
        say("  %-10.6f : 断言 %s" % (float(c_), str(e)[:30]))
        continue
    br_ = 2 * theta / (theta - c_)
    cf_ = (br_ - 1) * EGAM / 2
    bud = two - fam
    fl = cf_ * sa
    res = cf_ * sr
    share = float(sc / sa) if sa else 0
    ratio = float(res / bud) if bud > 0 else None
    say("  %-10.6f %-9.6f %-11.8f %-11.8f %-11.4f %-11.8f %-11s %s"
        % (float(c_), float(c_) / ETA, float(bud), float(fl), share, float(res),
           ("%.4f 倍" % ratio) if ratio else "预算<=0", ""))
    rows.append((float(c_), float(bud), float(fl), share, float(res), ratio))
say()
say("=== M42.2 最优 ===")
ok = [r for r in rows if r[5]]
if ok:
    best = min(ok, key=lambda r: r[5])
    say("  最小缺口 %.4f 倍：c=%.6f 预算=%.8f floor=%.8f 覆盖份额=%.4f 残余=%.8f"
        % (best[5], best[0], best[1], best[2], best[3], best[4]))
    say("  对照 M40（BFI 常数判据 ℓ<=T^{2/7}）：c=0.497857 覆盖份额 0.164683 残余 0.56609153 缺口 10.5797 倍")
else:
    say("  无可行行")

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M42_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M42_out.txt")
