# -*- coding: utf-8 -*-
"""main/M41 — floor 的网格伪影量化：floor 由顶层 v = floor(cap) 主导。

M40 观测：k=0.09517 时 b=0.305 给 floor 0.67770，b=0.307 给 0.98319（+45%），
而 cap 只从 433.718 变到 434.337 —— top 层的 1/(q0-v) 从 1/3.625=0.2759 跳到 1/1.625=0.6154。
故 floor 的离散值依赖 (a) step=2 的 t/x 网格奇偶（v 只能取偶数或奇数），
(b) cap 的小数部分。连续极限 ∫dv/(q0-v) 在 v→cap 处对数发散，离散下和【偏低】。

本脚本用 step ∈ {1, 2} 与两种 t 奇偶，对 b ∈ {0.303,...,0.311} 计算 floor，
给出「离散下和」与「连续上界估计」（把 top 层换成 ∫_{v_top}^{cap} dv/(q0-v)）。
测度因子随 step 调整：step=s 时 dt/t = s/(t+s)，dx_i/x_i = s/(x_i+s)，
dx4/x4^2 = (s/1000)*10^6/(x4+s)^2 = 1000*s/(x4+s)^2。
"""
import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, r"C:\Users\21790\Documents\Codex\2026-12-01\ni\outputs")
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor as mfloor, log

OUT = []
def say(s=""):
    OUT.append(s); print(s)

theta = Q(697, 800)
q0 = theta / 2
EGAM = Q(5614, 10000)
BOX = [(314, 318), (44, 48), (31, 35), (22, 26), (14, 19)]
C_BFI = theta * Q(4, 7)
S_PAR = Q(13, 1)
c = C_BFI
k = Q(9517, 100000)
bridge = 2 * theta / (theta - c)
coef = (bridge - 1) * EGAM / 2


def sigma(c, cap, k, b, step, tpar):
    """step = 网格步长（1/1000 单位），tpar = t 起点奇偶（0 或 1）。
    返回 (Sigma_离散下和, Sigma_连续上界, v_top, top层占比)。"""
    q1000 = q0 * 1000; c1000 = c * 1000; cap1000 = cap * 1000
    tlo = ceil(k * 1000); thi = mfloor(b * 1000)
    if tlo % 2 != tpar:
        tlo += 1
    xhi = mfloor(k * 1000)
    s2 = Q(step)
    fac = Q(1000) * (s2 ** 4) / Q(1000) ** 0          # 占位，下面用显式式
    sf = Q(0); sc = Q(0)
    vtop = None
    top_contrib = Q(0)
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
            if vtop is None or v > vtop:
                vtop = v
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
            for (lo, hi) in segs:
                if hi <= lo:
                    continue
                sf += base * (Q(1) / lo - Q(1) / hi)
                # 连续上界：把 [v, v+step] 层的 1/(q0-v) 换成 ∫ dv/(q0-v)
                w2 = max(q1000 - (v + s2), Q(1, 1000))
                if w2 < w:
                    top_contrib += base * (Q(1) / w - Q(1) / hi) * 0
                # 该层在连续极限下的贡献：base * (∫_{v}^{v+step} dv/(q0-v)) * (1/1/w 的归一)
                # 用 log 比：连续 = base * (1/w - 1/hi) * [log(w/w2)/(w - w2)] * w
                if w2 < w:
                    ratio = (Q(1) / w2 - Q(1) / w) / (Q(1) / w - Q(1) / w2) if w != w2 else Q(1)
                    # ∫_{v}^{v+s} dv/(q0-v) = log(w/w2) ；离散取 1/w * s
                    # 修正因子 = log(w/w2) / (s/w)
                    corr = Q(int(round(log(float(w) / float(w2)) * 10 ** 12)), 10 ** 12) / (s2 / w)
                    sc += base * (Q(1) / w - Q(1) / hi) * corr
                else:
                    sc += base * (Q(1) / w - Q(1) / hi)
    return sf, sc, vtop


say("=== M41.0 floor 的网格伪影：step 与 t 奇偶 ===")
say("  系数 (K-1)e^{-γ}/2 = %.6f   k = %.5f   c = %.10f" % (float(coef), float(k), float(c)))
say("  %-8s %-8s %-6s %-6s %-12s %-12s %-12s %-10s %s"
    % ("b", "cap*1000", "step", "tpar", "v_top", "离散floor", "连续floor", "比值", "缺口(连续)"))
best = None
for b in (Q(303, 1000), Q(305, 1000), Q(307, 1000), Q(309, 1000), Q(311, 1000)):
    gap_ = q0 - (2 * c + b) / 3
    rho = gap_ / (S_PAR + 1) * Q(99, 100)
    cap = (2 * c + b) / 3 + rho * Q(101, 100)
    for step in (2, 1):
        for tpar in ((0, 1) if step == 2 else (0,)):
            t0 = time.time()
            sf, sc, vtop = sigma(c, cap, k, b, step, tpar)
            say("  %-8.4f %-8.3f %-6d %-6d %-12s %-12.8f %-12.8f %-10.4f %s"
                % (float(b), float(cap * 1000), step, tpar,
                   ("%.3f" % float(vtop)) if vtop is not None else "-",
                   float(coef * sf), float(coef * sc),
                   float(sc / sf) if sf else 0,
                   "%.4f 倍" % (float(coef * sc) / 0.07039298)))
            if best is None or float(coef * sc) > best[0]:
                best = (float(coef * sc), float(b), step, tpar, float(coef * sf))
say()
say("=== M41.1 结论 ===")
say("  连续上界最大 floor = %.8f U（b=%.4f, step=%d, tpar=%d，离散 %.8f）"
    % (best[0], best[1], best[2], best[3], best[4]))
say("  ⟹ 相对预算 0.07039298U 的缺口 = %.4f 倍（连续上界口径）" % (best[0] / 0.07039298))
say("  离散下和（step=2, 偶 t）在 b=0.305 给 0.67770，是【偏低】的网格值；")
say("  连续极限把 top 层 v=floor(cap) 的 1/(q0-v) 换成 ∫dv/(q0-v)（对数），floor 显著上升。")

with open(r"D:\Codex-数学研究\erdos-formalize\bv35_attack\main\M41_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(OUT) + "\n")
print("\n[written] main/M41_out.txt")
