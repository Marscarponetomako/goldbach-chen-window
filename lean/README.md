# Lean 文件

例外集攻关相关的 Lean 形式化，分两批来源。**本会话（2026-12-03）未重编译任何文件** ——
当前可用内存不足，Lean 只能走 `compile.py` 排队。接手者请自行复编后再引用结论。

## `ours/`（我们写的）

| 文件 | 字节 | 内容 |
|---|---|---|
| `OriginWindowBV35.lean` | 29951 | 条件性 BV(3/5) ⟹ `R₂(I) ≥ (0.00723562+o(1))U`；`C₀`、`𝔖(N)`、`Iset`、`r2`、`U`、`winCount` 的定义与主定理。上次编译记录：退出码 0、无 `sorry`、只 `import Mathlib`、9 条 `#print axioms` 全为标准公理 |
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

- `(H-BFI-ℓ)` 的**分裂条件**已在 `bv35_attack/m2/report.md` 里给出精确证明（M2-A2），
  尚未 Lean 化；`S8_CharacterInduction.lean` 的 `lambda_prime_half` 是它的局部构件。
- `LeaseTailTransfer.lean` 对应 Codex §22 的例外集定理（`N ∉ B` 时 `E₈ = o(U)`）。
- 条件性路线（(A1)+(A2) ⟹ `E₈ = o(U)`）目前**没有** Lean 形式化。
