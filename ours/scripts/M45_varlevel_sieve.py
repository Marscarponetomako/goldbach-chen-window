# -*- coding: utf-8 -*-
"""main/M45 — 可变水平筛的主项变化 Δlogterm 与预算。

构造（把 Lichtman Prop 5.4 的可变水平用进**筛本身**，不只用在误差项）：
  对标记素数 ℓ（指数 t），标记上筛的水平取 N^{c(t)}，其中
      c(t) = c                 (t ≤ t₀ = 2θ_η − 3c)
      c(t) = (2θ_η − t)/3      (t > t₀)
  此时 E₈ 的模数按定义 ≤ N^{c(t)} = x^{θ(t₁)}，全部落在 Prop 5.4 射程内 ⟹ E₈ = o(U)。

主项（check_chen_refined.budget 的双水平公式）：
  logterm = (2/d)log(d/k−1) − (1/c)·log[b(c−k)/(k(c−b))]
          = (2/d)log(d/k−1) − ∫_k^b (1/c)[1/(c−t) + 1/t] dt
  变量版把 c 换成 c(t)：
  logterm_var = (2/d)log(d/k−1) − ∫_k^b (1/c(t))[1/(c(t)−t) + 1/t] dt
  Δlogterm = −∫_{t₀}^{b} [ (1/c(t))(1/(c(t)−t)+1/t) − (1/c)(1/(c−t)+1/t) ] dt   （< 0）

本脚本计算 Δlogterm 与 budget_var ≈ budget_uniform + Δlogterm（corr 的 c-依赖另估）。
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


def delta_logterm(c, k, b, n=4000):
    """Δlogterm = −∫_{t0}^{b} [ (1/c(t))(1/(c(t)−t)+1/t) − (1/c)(1/(c−t)+1/t) ] dt"""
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


say("=== M45.0 可变水平筛：Δlogterm 与预算 ===")
say("  c(t) = c (t ≤ t₀ = 2θ_η−3c)  ；  c(t) = (2θ_η−t)/3 (t > t₀)")
say("  E₈ 模数按定义 ≤ N^{c(t)} = x^{θ(t₁)} ⟹ Lichtman Prop 5.4 全覆盖 ⟹ E₈ = o(U)")
say()
say("  %-10s %-8s %-8s %-9s %-11s %-11s %-11s %-11s %s"
    % ("c", "k", "b", "t₀", "预算(均匀)", "Δlogterm", "预算(可变)", "E₈残余", "判定"))
rows = []
for c_ in (Q(497857, 1000000), Q(495, 1000), Q(4925, 1000), Q(49, 100)):
    for k_ in (Q(9517, 100000),):
        for b_ in (Q(311, 1000), Q(305, 1000), Q(303, 1000), Q(3017, 10000)):
            if k_ + 3 * b_ <= 1:
                continue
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
            except (AssertionError, ZeroDivisionError, ValueError) as e:
                say("  %-10.6f %-8.5f %-8.4f : 断言 %s" % (float(c_), float(k_), float(b_), str(e)[:26]))
                continue
            bud = two - fam
            dl, t0 = delta_logterm(c_, k_, b_)
            bud_var = bud + dl
            say("  %-10.6f %-8.5f %-8.4f %-9.6f %-11.8f %-11.8f %-11.8f %-11s %s"
                % (float(c_), float(k_), float(b_), t0, float(bud), float(dl), float(bud_var),
                   "o(U)", "**闭合**" if bud_var > 0 else "预算<=0"))
            rows.append((float(c_), float(k_), float(b_), float(bud), float(dl), float(bud_var)))
say()
say("=== M45.1 结论 ===")
ok = [r for r in rows if r[5] > 0]
if ok:
    best = max(ok, key=lambda r: r[5])
    say("  可变水平预算为正的最大值 %.8f U：c=%.6f k=%.5f b=%.4f（均匀预算 %.8f，Δlogterm %.8f）"
        % (best[5], best[0], best[1], best[2], best[3], best[4]))
    say("  ⟹ 此时 E₈ = o(U)（Lichtman Prop 5.4 全覆盖），预算 > 0 ⟹ 租约闭合（待核 a-一致与短区间）")
else:
    say("  全部预算(可变) ≤ 0 —— 可变水平的 Δlogterm 吃掉了均匀预算")
    if rows:
        best = max(rows, key=lambda r: r[5])
        say("  最接近：c=%.6f b=%.4f 预算(可变)=%.8f（均匀 %.8f，Δ %.8f）"
            % (best[0], best[2], best[5], best[3], best[4]))

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M45_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M45_out.txt")
