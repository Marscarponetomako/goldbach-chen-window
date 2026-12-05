# Lean 文件

2026-12-03 通过项目 `compile.py` 队列重编译 `ours/OriginWindowBV35.lean`。退出码 0，无占位证明，主定理的公理为 `propext`、`Classical.choice`、`Quot.sound`。新文件 `ChenMarkedPacking.lean` 也已排队编译，退出码 0。其余文件沿用各自的历史记录。

## `ours/`（我们写的）

| 文件 | 字节 | 内容 |
|---|---|---|
| `OriginWindowBV35.lean` | 29615 | `origin_window_of_bv35` 的输入为区间 π 包络 `BV35π` 和在充分大偶数原点窗上一致成立的 `SieveHyp`。后者假设 `r2 ≥ c₀ U + Σ coef·primeErr`，`c₀≥7/1000`。文件内部证明 `mertens_uniform`，见证为 `κ=2C₀>0`。对充分大偶数、`0<A≤4H`、`2A≤N`、`A+H≤N`、`H≥N^(697/800)`，得到窗计数下界，常数可取 `7/32000`。 |
| `ChenMarkedPacking.lean` | 2197 | `two_groups` 对满足逐前缀容量条件的任意有限列表构造两组；`four_cells_impossible` 核验唯一分解矩阵的秩障碍。两条引理只依赖标准公理。 |
| `S3_WindowCount.lean` | 9198 | 筛余项恒等式 `sieve_remainder_identity`、单标记上界 `oneMark_le_indicator`、`windowSet`/`R2` 的定义与 `card_filter_windowSet_eq_R2` |
| `S8_CharacterInduction.lean` | 5811 | Möbius 乘法性、`λ` 在标记素数处的 `1/2` 因子、平方自由与 `|μ| ≤ 1`、带符号系数绝对值 `≤ 1` |
| `S10_LocalOrder.lean` | 14318 | CRT 环同构、单位群基数、诱导特征及其阶（`orderOf_inducedChar` 等） |
| `ChenSwitchCertificate.lean` | 7712 | 切换证书的有理数常数（`k=3/32`、`b=1/3`、`c=39/80`）与 `roundedUp` 上取整。**与 Codex 的同名文件字节相同**（SHA256 `5790F6713AA643CC…`） |

## `codex/`（Codex 写的，取自其只读源 `outputs/`）

| 文件 | 字节 | 内容 |
|---|---|---|
| `LeaseTailTransfer.lean` | 6599 | §22 的吸收不等式：`centered_difference`、`odd_crossing`、`local_density`、`remaining_budget`、`cutoff_geometry`、`compare_lower_polynomials` |
| `ChenOddPrefix.lean` | 5764 | 逐前缀上筛的三明治 `sieve_sandwich`、停时价格 `stop_price`、第三位置截断 `allowThird` |
| `LeaseShortPairs.lean` | 5129 | 短移位窗质量 `window_mass`、`short_shift_bound`、Vaughan 分解 `vaughan_split`、模数唯一性 |
| `BVFourthMoment.lean` | 6423 | Newton 恒等式、四阶矩 `fourth_le_distinct`、算术级数权与块界 `progression_block` |
| `BalancedTriple.lean` | 2961 | 三重良分解的常数：`four_product`、`triple_chord`、`log_lower`、`positive_margin` |
| `OriginGoldbach.lean` | 9921 | 截断下界 `truncated_lower`、网格存在性 `mesh_exists`、子窗 `subwindow`（**注意其假设含 `A ≤ H`**） |
| `OriginGoldbachToolkit.lean` | 2642 | 窗上素数幂误差、块 Bessel、GRH 指数预算 `grh_exponent_budget`。**依赖外部模块 `GoldbachCircleToolkit.PlancherelMellinPrimeKit`，本目录未附，无法独立编译** |

## 与例外集的关系

- M2-A2 证明逐模数分解的可行性。实际权的单卷积形式已有反例，稍放大水平后的多卷积分解有纸面证明，详细量词见 [核验](../ours/P0-P1-核验.md)。
  尚未 Lean 化；`S8_CharacterInduction.lean` 的 `lambda_prime_half` 是它的局部构件。
- `LeaseTailTransfer.lean` 对应 Codex §22 的例外集定理（`N ∉ B` 时 `E₈ = o(U)`）。
- 条件性路线（(A1)+(A2) ⟹ `E₈ = o(U)`）目前**没有** Lean 形式化。

## 中点临界窗

预印本的 [Lean 工程](midpoint-window/README.md) 以 `MidpointSelberg.lean` 为编译入口。`MidpointSeed`、`MidpointRosser` 和 `MidpointTheta` 处理平方因子损失、有限下筛权和指定窗位置的分布误差。`MidpointDebit` 和 `MidpointSelberg` 处理实际扣项、无序三标记、Selberg 余项及局部密度的改变。逐偶数正下界的两项解析前提仍是 `SeedLower` 和 `DebitUpper`。
