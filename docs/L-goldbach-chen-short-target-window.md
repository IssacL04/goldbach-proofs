# `L-goldbach-chen-short-target-window` 证明进展、核心推导与后续路线总览

- **任务编号**：`L-goldbach-chen-short-target-window`（路线：`exceptions`，434 分，`challenge_only: true`）
- **AI4S 工作编号**：`AW-000003`（项目：Goldbach）
- **冻结命题文件**：[L-goldbach-chen-short-target-window.json](../research/problems/goldbach/routes/exceptions/tasks/L-goldbach-chen-short-target-window.json)
- **冻结命题 SHA-256**：`b2f0ecd7d0879c9d89bc3a10c78c397b236d367777d42a3569acad34583bf74d`
- **工作分支**：`goldbach/L-goldbach-chen-short-target-window/55fe7291`（个人 Fork：`IssacL04/goldbach-proofs`）
- **锁定工具链与公理要求**：Lean `4.36.0`，仅允许标准公理 `[propext, Classical.choice, Quot.sound]`，禁止 `ResearchSupport.GRH` 与 `tools/goldbach.py` 静态门禁违例项
- **当前状态**：阶段性归档暂停（34 个本地 `ChenShortTarget*.lean` 模块全部零 `sorry` 通过锁定版 Lean `4.36.0` 编译核验，其中平方根短窗主干归约链与深次弧 Cramér 频格 $L^2$ 界已 100% 无条件闭合；尚未向官方任务台提交核验）

---

## 目录

1. [冻结命题陈述](#1-冻结命题陈述)
2. [总体架构与当前证明进度全貌](#2-总体架构与当前证明进度全貌)
3. [主干归约链 16 个核心 Lean 模块清单](#3-主干归约链-16-个核心-lean-模块清单)
4. [前期与辅助探索 18 个已核验 Lean 模块归档](#4-前期与辅助探索-18-个已核验-lean-模块归档)
5. [关键解析推导详录（由原拆分专题笔记完整并入）](#5-关键解析推导详录由原拆分专题笔记完整并入)
   - [5.1 平滑算子 `smoothedWeight` 的单 Farey 频率分离与非共振界](#51-平滑算子-smoothedweight-的单-farey-频率分离与非共振界)
   - [5.2 真预筛素数项、物理平滑项与换筛三素因子项的深次弧频格界](#52-真预筛素数项物理平滑项与换筛三素因子项的深次弧频格界)
   - [5.3 粗模型三分法与平衡半素数双侧 Heath-Brown 频格界](#53-粗模型三分法与平衡半素数双侧-heath-brown-频格界)
   - [5.4 早期阶段性里程碑与长窗/同余/色散进展记录](#54-早期阶段性里程碑与长窗同余色散进展记录)
6. [上游新引理调研与模块导入兼容性矩阵](#6-上游新引理调研与模块导入兼容性矩阵)
7. [关键数学障碍排查记录（防踩坑指南）](#7-关键数学障碍排查记录防踩坑指南)
8. [剩余三步无条件完整技术路线图（后续接续指南）](#8-剩余三步无条件完整技术路线图后续接续指南)
   - [8.1 Gap 2：直接闭合短窗 Cramér 比较 `ChenShortCramerComparison`](#81-gap-2直接闭合短窗-cramér-比较-chenshortcramercomparison)
   - [8.2 Gap 3：闭合短窗主筛缺陷比较 `ChenShortMainComparisonLog`](#82-gap-3闭合短窗主筛缺陷比较-chenshortmaincomparisonlog)
   - [8.3 Gap 4：单文件整合、洁净室编译与保密提交](#83-gap-4单文件整合洁净室编译与保密提交)
9. [本地编译复现与静态门禁速查](#9-本地编译复现与静态门禁速查)

---

## 1. 冻结命题陈述

称素数 $p$ 为**陈素数**（`IsChenPrime p`），若 $p$ 为素数且 $p+2$ 按重数计至多有两个素因子（$\Omega(p+2) \le 2$）。记 $E(X,H)$ 为闭区间 $[X, X+H]$ 中满足 $n \equiv 4 \pmod 6$ 且无法表为两个陈素数之和（允许两加数相等、无加数间距限制）的例外整数集合。

冻结目标要求无条件证明：存在绝对常数 $0 < \delta < 1$ 与阈值 $T \in \mathbb{N}$，使得对**每一个**起点 $X \ge T$ 和**每一个**窗口长度 $H \in \mathbb{N}$，只要 $\sqrt{X} \le H \le X$，都有

$$
|E(X, H)| \le H^{1 - \delta}.
$$

---

## 2. 总体架构与当前证明进度全貌

围绕上游 `ChenCoprimeShiftProducts.lean`（Grimmelt–Teräväinen 双陈素数全区间幂节省框架）向**任意起点平方根短窗** $[s, s+H]$（$H \ge \sqrt{N}$）的升级，整个证明已拆解为清晰的模块化流水线：

```
冻结命题 L-goldbach-chen-short-target-window
  ▲  frozen_short_target_of_weak_boxes (ChenShortTargetBoxTransfer.lean) [已证]
  │  三尺度弱箱覆盖 + 闭区间细分
局部弱箱计数 (5N/4 ≤ s, s+H ≤ 7N/4, H = ⌈√N⌉₊)
  ▲  chen_short_weak_boxes_of_log_comparisons (ChenShortTargetMaskedBessel.lean) [已证]
  │  ├─ 逐点主项下界: chen_cross_model_pointwise (ChenShortTargetCrossModel.lean) [已证]
  │  │    (F * G)(m) ≥ c · m · (paperSeries m + 1)
  │  ├─ 中间 Bonferroni 截断项 E₄, E₅: chen_mixed_pair_short_comparison (ChenShortTargetMiddle.lean) [已证]
  │  │    平方根短窗无条件幂节省 ≤ 72 · H · N^(-97 a⁴ / 100)
  │  └─ 局部版式 (8.1) 合成: chen_short_equation_eight_one_log (ChenShortTargetMaskedBessel.lean) [已证]
  │
  ├──► [待闭合 Gap 3] 短窗主筛缺陷比较 ChenShortMainComparisonLog (mainDefect / bandRemovalGap)
  │      └─ 三频区归约器 chen_main_comparison_log_of_three_zone [已证]
  │
  └──► [半闭合 → 待闭合 Gap 2] 短窗 Cramér 缺陷比较 ChenShortCramerComparison (chenRawCramerDefect, tri = false / true)
         ├─ 深次弧频格 L² 幂节省 (Outside N ⌈N^(15a³)⌉₊ ⌊N^(1/2 - 25a³)⌋₊):
         │    chen_cramer_deep_cells_unconditional (ChenShortTargetBalancedRoughCells.lean) [已证！无条件闭合]
         └─ 厚弧频区 W_thick (q' ≤ 6D·⌈N^(15a³)⌉₊) 上的特征分解与短窗 Bessel 估计 [路线已锁定，待形式化]
```

**已完成的核心突破**：
1. **逐点跨模型主项下界已无条件闭合**：证明了对中央区间内所有 $m \equiv 4 \pmod 6$，真实归一化陈筛权与双侧粗 Cramér 模型的卷积具有逐点正下界 $c m (\mathfrak{S}(m)+1)$，从而将全部误差分析严格锁定在一侧乘真实陈筛权 $F$ 的双线性卷积框架内。
2. **中间混合筛误差 $E_4, E_5$ 已无条件闭合**：在平方根短窗上证明了 $\le 72 H N^{-97 a^4 / 100}$ 的一致例外数上界。
3. **局部移位 Bessel 三频区框架已无条件闭合**：移植并升级了 `masked_product_window_bessel`，将短窗例外计数化归为窄核 $L^\infty$、中间带全局 $L^2$ 与深次弧宽 $1/\lceil\sqrt{N}\rceil$ 单频格局部 $L^2$ 三部分。
4. **`chenRawCramerDefect` 的深次弧频格 $L^2$ 幂节省（原 Gap 1）已 100% 无条件闭合**：跨越 12 个模块，完整消去了真实 `paperPreSieve`、物理平滑核 `smoothedWeight`、普通素数 `vonMangoldt`、换筛三素因子项 `tripleLambda`、中等素因子合数项 `indMed` 以及最难的窄壳层平衡半素数项 `indBal`（含双侧三阶 Heath-Brown 分箱、离散对数格点周期 DFT 拆权与光滑矩形缩放能量估计），最终得到无条件定理 `chen_cramer_deep_cells_unconditional`。

---

## 3. 主干归约链 16 个核心 Lean 模块清单

以下 16 个模块构成当前通向冻结命题的直接证明主干，位于 `lean/Conjectures/Goldbach/` 下，均已在锁定版 Lean `4.36.0` 下以 `rc=0`、零警告、零 `sorry`、标准公理集 `[propext, Classical.choice, Quot.sound]` 编译通过：

| 序号 | 模块文件 | 核心定理 / 定义 | 数学职责 |
| --- | --- | --- | --- |
| 1 | [ChenShortTargetBoxTransfer.lean](../lean/Conjectures/Goldbach/ChenShortTargetBoxTransfer.lean) | `frozen_short_target_of_weak_boxes` | 用三个相近尺度的局部弱箱覆盖任意起点 $[X, X+H]$（$\sqrt{X} \le H \le X$），将局部弱箱上界传递为冻结命题的 $H^{1-\delta/2}$ 例外界 |
| 2 | [ChenShortTargetCrossModel.lean](../lean/Conjectures/Goldbach/ChenShortTargetCrossModel.lean) | `chen_cross_model_pointwise` | 对中央区间 $5N/4 \le m \le 7N/4$、$m \equiv 4 \pmod 6$ 证明真实陈筛权与双粗 Cramér 模型卷积的逐点主项下界 $c m (\mathfrak{S}(m)+1)$ 及短区间无权计数 |
| 3 | [ChenShortTargetBoxReduction.lean](../lean/Conjectures/Goldbach/ChenShortTargetBoxReduction.lean) | `chen_weak_boxes_of_true_test`、`chen_short_target_of_true_comparisons` | 将局部弱箱计数化归为以真实陈筛权为测试序列的短窗比较条件 |
| 4 | [ChenShortTargetCommonHighpass.lean](../lean/Conjectures/Goldbach/ChenShortTargetCommonHighpass.lean) | 统一物理高通算子与预筛谱比较引理 | 通过单一物理高通算子对齐真陈预筛谱与模型谱 |
| 5 | [ChenShortTargetTransfer.lean](../lean/Conjectures/Goldbach/ChenShortTargetTransfer.lean) | `ChenShortMainComparison`、`ChenShortCramerComparison`、`chen_short_equation_eight_one_for` | 连接局部版式 (8.1) 的六个误差通道与两类核心短窗比较谓词 |
| 6 | [ChenShortTargetMiddle.lean](../lean/Conjectures/Goldbach/ChenShortTargetMiddle.lean) | `chen_mixed_pair_short_comparison` | **无条件闭合**中间素数段 Bonferroni 奇偶截断误差 $E_4, E_5$，在每个平方根短窗上给出 $\le 72 H N^{-97 a^4 / 100}$ 例外界 |
| 7 | [ChenShortTargetSpectrum.lean](../lean/Conjectures/Goldbach/ChenShortTargetSpectrum.lean) | 滑动窗口平移自相关恒等式与谱传递定理 | 建立长度 $B = \lceil\sqrt{N}\rceil$ 滑窗平方和与全局平移自相关 $C_f(d)$、频域能量之间的精确转换 |
| 8 | [ChenShortTargetSmoothedFarey.lean](../lean/Conjectures/Goldbach/ChenShortTargetSmoothedFarey.lean) | `farey_nonnearest_inv_sum`、`chen_short_smoothed_nearest_mode`、`chen_short_smoothed_nonresonant_bound` | 证明有限窗口上真实 `smoothedWeight` 对最近 Farey 模态的剥离余项一致界与非共振频率点值幂节省 |
| 9 | [ChenShortTargetBalancedCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedCells.lean) | `IsBalancedRough`、`rough_minFac_trichotomy`、`periodicDFT_inversion`、`stepReciprocal_dft_l1_le` | 建立粗数最小素因子三分法，以及 $\mathbb{Z}/K\mathbb{Z}$ 上阶跃倒数权离散变差与周期 DFT $\ell^1$ 范数 $O(1)$ 界（用于无损拆开跨因子 $1/\log$ 权） |
| 10 | [ChenShortTargetMaskedBessel.lean](../lean/Conjectures/Goldbach/ChenShortTargetMaskedBessel.lean) | `masked_product_window_bessel`、`chen_three_zone_exceptions`、`chen_short_equation_eight_one_log`、`chen_short_weak_boxes_of_log_comparisons`、`chen_short_target_of_three_zones` | 建立平移局部 Bessel 不等式与三频区（窄主弧 $L^\infty$ + 厚弧环带 $L^2$ + 深次弧单频格 $L^2$）例外计数总控器，并支持对数因子吸收版主筛比较 `ChenShortMainComparisonLog` |
| 11 | [ChenShortTargetPresieveCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetPresieveCells.lean) | `Outside`、`chenThickArcs`、`combination_energy`、`presieve_fourier_cell_le`、`smoothedWeight_deep_cell_le`、`chen_cramer_deep_cells_of_raw_model` | 在参数 $Q = \lceil N^{15a^3}\rceil$、$A = \lfloor N^{1/2 - 25a^3}\rfloor$ 下展开真实 `paperPreSieve`（有理平移保持 `Outside` 稳定性），无条件消去深次弧上的 `smoothedWeight` 项 $E_0$ |
| 12 | [ChenShortTargetMangoldtCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetMangoldtCells.lean) | `vonMangoldt_and_primeWeight_interval_deep_cell_le`、`vonMangoldt_power_deep_cell_le` | 在小幂尺度 $g = \lfloor N^{a^3/100}\rfloor$ 实例化三阶 Heath-Brown 分箱定理，无条件给出区间截断 `vonMangoldt` 的深次弧频格 $L^2$ 幂节省 |
| 13 | [ChenShortTargetRawDeepCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetRawDeepCells.lean) | `fourierOn_real_cell_L2_le`、`increasing_weight_cell_L2_le`、`bilinear_band_deep_cell_le`、`tripleLambda_deep_cell_le`、`asymmetric_rough_conv_deep_cell_le`、`chen_cramer_deep_cells_of_cramer_only` | 无条件证明非对称双线性频带 `convBand` 与换筛三素因子项 `tripleLambda` 的深次弧频格界，将 `tri = false / true` 两分支统一归约为纯粗模型 `CramerDeepCellBound N a` |
| 14 | [ChenShortTargetCramerTrichotomy.lean](../lean/Conjectures/Goldbach/ChenShortTargetCramerTrichotomy.lean) | `cramer_eq_trichotomy_sum`、`indPrime_deep_cell_le`、`indMed_deep_cell_le`、`cramer_deep_cell_of_balanced_prime_pairs` | 将 `cramerDifference` 精确分解为大素数 `indPrime`、中等最小素因子合数 `indMed` 与双平衡素数对 `indBal`，无条件消去前两项 |
| 15 | [ChenShortTargetBalancedTypeII.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedTypeII.lean) | `indBal_prefix_of_mangoldtTail_conv`、`mangoldtTail_eq_sum_active_tailBox`、`weighted_typeII_box_conv_cell_le` | 对平衡素数对两侧同时作三阶 Heath-Brown 分箱展开，结合周期 DFT 拆开 $1/(\log p \log q)$ 权并接入双线性频格估计，无条件消去全部含 $\ge N^{a^3/5}$ 子积的 Type II 箱 |
| 16 | [ChenShortTargetBalancedRoughCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedRoughCells.lean) | `weighted_smoothRectangle_scaled_saving`、`weighted_residual_pair_conv_cell_le`、`balanced_prime_pair_deep_cell_unconditional`、`cramer_deep_cell_unconditional`、**`chen_cramer_deep_cells_unconditional`** | 消去双侧光滑大变量残差矩形箱，**无条件完整证明** `chenRawCramerDefect`（`tri = false` 与 `tri = true`）在深次弧上每格宽 $\le 1/\lceil\sqrt{N}\rceil$ 的 $L^2$ 能量 $\le N^{1 - a^3/200}$ |

---

## 4. 前期与辅助探索 18 个已核验 Lean 模块归档

除上述 16 个主干模块外，本分支在推进过程中还沉淀了以下 18 个零 `sorry`、已通过锁定版 Lean `4.36.0` 编译核验的阶段性模块（在最终单文件打包时仅按需抽取被主干引用的引理）：

| 模块文件 | 主要内容与已证结论 |
| --- | --- |
| [ChenShortTargetWindow.lean](../lean/Conjectures/Goldbach/ChenShortTargetWindow.lean) | 早期主证明合集（约 2.05 MiB）：含 $\log^{36} X$ 窗口双陈正比例表示、`chen_pair_short_second_moment` 平方根短窗二阶矩、`chen_retained_exception_count`、`chen_actual_rosser_density`、`chen_full_rosser_typeI`、小筛模数双线性均方与固定幂反射粗数估计 |
| [ChenShortTargetAutocorrelation.lean](../lean/Conjectures/Goldbach/ChenShortTargetAutocorrelation.lean) | 有限滑窗族的共频平移自相关精确恒等式 `chen_block_fourier_lag_identity` 与单侧实部判据（权重 $B - |d|$） |
| [ChenShortTargetDeepCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetDeepCells.lean) | 深次弧频率集在有理平移下的稳定性 `translate_high`、线性组合频格能量与预筛四小除数相位总质量原型（其升级版已并入 `ChenShortTargetPresieveCells.lean`） |
| [ChenShortTargetWheelMass.lean](../lean/Conjectures/Goldbach/ChenShortTargetWheelMass.lean) | 轮筛允许剩余类质量与局部密度基础估计 |
| [ChenShortTargetWheelSeries.lean](../lean/Conjectures/Goldbach/ChenShortTargetWheelSeries.lean) | 幂轮筛局部密度与上游奇异级数 `paperSeries` 的逐素数欧拉因子比较（供 `ChenShortTargetCrossModel.lean` 调用） |
| [ChenShortTargetWheel.lean](../lean/Conjectures/Goldbach/ChenShortTargetWheel.lean) | 基于上游短算术级数素数对输入的小模数轮筛陈允许类归约 `chen_admissible_ap_windows_of_short_ap` |
| [ChenShortTargetGlobal.lean](../lean/Conjectures/Goldbach/ChenShortTargetGlobal.lean) / [ChenShortTargetGlobalUpstream.lean](../lean/Conjectures/Goldbach/ChenShortTargetGlobalUpstream.lean) | 从全区间双陈幂节省传递至所有长窗口 $H \ge X^{1 - \eta/2}$ 及除 $O(X^{1 - \eta/2})$ 个异常起点外的全部平方根短窗 |
| [ChenShortTargetLogPower.lean](../lean/Conjectures/Goldbach/ChenShortTargetLogPower.lean) / [ChenShortTargetUnbalanced.lean](../lean/Conjectures/Goldbach/ChenShortTargetUnbalanced.lean) | 单陈 $\log^{19} X$、双陈 $\log^{36} X$ 与 $\log^{38} X$ 短窗口的无条件正密度可表示性下界 |
| [ChenShortTargetWu.lean](../lean/Conjectures/Goldbach/ChenShortTargetWu.lean) | 从吴杰 $t^{0.971}$ 单陈素数短区间下界假设推导出所有起点 $H \ge X^{0.942841}$ 窗口的双陈正比例表示 |
| [ChenShortTargetRichert.lean](../lean/Conjectures/Goldbach/ChenShortTargetRichert.lean) | 独立核验的带权 Richert 线性筛切口估计 |
| [ChenShortTargetMixed.lean](../lean/Conjectures/Goldbach/ChenShortTargetMixed.lean) / [ChenShortTargetMixedRows.lean](../lean/Conjectures/Goldbach/ChenShortTargetMixedRows.lean) / [ChenShortTargetMean.lean](../lean/Conjectures/Goldbach/ChenShortTargetMean.lean) | 真实陈素数与筛模型混合卷积短窗总量下界、混合筛行不同目标数计数与短窗均方工具 |
| [ChenShortTargetDispersion.lean](../lean/Conjectures/Goldbach/ChenShortTargetDispersion.lean) / [ChenShortTargetCenteredDispersion.lean](../lean/Conjectures/Goldbach/ChenShortTargetCenteredDispersion.lean) / [ChenShortTargetHarman.lean](../lean/Conjectures/Goldbach/ChenShortTargetHarman.lean) | Linnik 色散法稀疏行估计、中心化 CRT 全筛水平估计与 Harman 筛权小联合周期（$\le v^{71}$）消去探索 |

---

## 5. 关键解析推导详录（由原拆分专题笔记完整并入）

本节将原拆分存放在 `docs/chen-short-target-smoothed-farey-mode.md`、`docs/chen-short-target-true-presieve-deep-cells.md` 与 `docs/chen-short-target-balanced-rough-cells.md` 中的全部解析公式、指数账与证明机制完整合入，并标注各自对应的已核验 Lean 定理。

### 5.1 平滑算子 `smoothedWeight` 的单 Farey 频率分离与非共振界

> **对应已核验模块**：[ChenShortTargetSmoothedFarey.lean](../lean/Conjectures/Goldbach/ChenShortTargetSmoothedFarey.lean)、[ChenShortTargetPresieveCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetPresieveCells.lean)

设 $I$ 为有限整数区间，$u : I \to \mathbb{C}$ 满足 $|u| \le U$。取整数 $T \ge 0$、$Q \ge 1$，记 $\mathcal{F}_Q$ 为 $[0,1)$ 中分母不超过 $Q$ 的既约 Farey 分数集，$e(x) = \exp(2\pi i x)$，$|g_q| \le 1$，定义有限物理平滑算子

$$
E(n) = \frac{1}{2T+1} \sum_{\xi = c/q \in \mathcal{F}_Q} g_q \sum_{m \in I,\, |n - m| \le T} u(m) e\bigl((m - n)\xi\bigr).
$$

在上游 `ChenCoprimeShiftProducts.lean` 的真实参数中，`shortArcKernel` 相位为 $e((T-j)\xi)$，`smoothedWeight` 约束 $m + j = n + T$，恰好合并为 $e((m-n)\xi)$；具体参数为 $R = \lceil N^{a^3} \rceil$、$Q_{\mathrm{sm}} = R^2$、$T = \lfloor N / R^4 \rfloor$、$g_q = \mathrm{smoothDenominator}(R, q) = \mathrm{chenBump}(\log q / \log R)$（满足 $|g_q| \le 1$），输入 $u$ 为截断在 $I = (N/2, N]$ 上的 `roughModelDifference`（由 `difference_height` 对任意固定 $\eta > 0$ 有 $U \le N^\eta$）。

设 $J$ 为至多含 $B \ge 1$ 个连续整数的输出窗口（允许再与另一区间相交）。对任意实频率 $\alpha \in \mathbb{R}/\mathbb{Z}$，任取圆周距离最近的 $\xi_* \in \mathcal{F}_{Q_{\mathrm{sm}}}$，记 $E_*$ 为仅保留 $\xi_*$ 单项的同型卷积，$\Delta = \|\alpha - \xi_*\|_{\mathbb{R}/\mathbb{Z}}$，$L = (2T + B)/(2T + 1)$。则成立两条一致点值不等式（对应 `chen_short_smoothed_nearest_mode` 与 `chen_short_smoothed_nonresonant_bound`）：

$$
\left| \sum_{n \in J} \bigl(E(n) - E_*(n)\bigr) e(\alpha n) \right| \le L U Q_{\mathrm{sm}}^2 \bigl(1 + \log Q_{\mathrm{sm}}^2\bigr),
$$

$$
\left| \sum_{n \in J} E(n) e(\alpha n) \right| \le L U \Bigl[ \min\bigl\{B, (2\Delta)^{-1}\bigr\} + Q_{\mathrm{sm}}^2 \bigl(1 + \log Q_{\mathrm{sm}}^2\bigr) \Bigr].
$$

**证明要点**：固定输入点 $m$ 与 Farey 分数 $\xi$，允许的 $n$ 组成区间 $J \cap [m-T, m+T]$，利用 $|\sin(\pi t)| \ge 2\|t\|$ 得几何级数和绝对值不超过 $\min(B, (2\|\alpha - \xi\|)^{-1})$；有贡献的 $m$ 至多 $2T + B$ 个，给出因子 $LU$。不同 Farey 分数的圆周间距至少为 $Q_{\mathrm{sm}}^{-2}$，按距 $\alpha$ 递增排序后第 $k \ge 2$ 个分数的距离至少为 $(k-1)/(2 Q_{\mathrm{sm}}^2)$，总项数不超过 $Q_{\mathrm{sm}}^2$（`farey_indices_card`），对 $k \ge 2$ 求调和级数（`farey_nonnearest_inv_sum`）即得第一式，补回最近模态得第二式。

**乘上真实预筛 `paperPreSieve` 后的深次弧消去**：设 $\rho = a^3$（$0 < a \le 1/40200$），$D = \lfloor \exp(\mathrm{betaDepth}(N,a)) \rfloor \le N^{\rho/100}$，$M = \mathrm{modelNorm}(\mathrm{modelLevel}(a^4, N)) \ll \log N$。因 $202 a^4 \le a^3/100$，可调用 `beta_pre_weight_identity` 与 `beta_divisor_bound` 将两个布尔分支的真实预筛展开为

$$
\beta_t(n) = M \sum_{d \le D} \lambda_d \, 1_{d \mid n} \, 1_{(n, 6) = 1}, \qquad |\lambda_d| \le 1.
$$

用模 $v = [d, e] \le 6D$（$e \mid 6$）的加法特征展开整除条件，总相位系数绝对值之和不超过 $4DM$。在深次弧参数 $Q = \lceil N^{15\rho} \rceil \ge R^2$、$A = \lfloor N^{1/2 - 25\rho} \rfloor$ 下，对任意 $\alpha \in \mathrm{Outside}(N, Q, A)$、任意 $v \le 6D$ 与任意 $c/q \in \mathcal{F}_{R^2}$，由厚弧排除定义必有 $\|\alpha + j/v - c/q\|_{\mathbb{R}/\mathbb{Z}} > 1/(qA)$，从而平滑项全长 Fourier 变换在深次弧上满足一致点值上界

$$
\sup_{\alpha \in \mathrm{Outside}(N, Q, A)} \bigl|\widehat{1_I E_0 \cdot \beta_t}(\alpha)\bigr| \ll_{a, \eta} A N^{10\rho + \rho/100 + 2\eta} \ll N^{1/2 - 14\rho},
$$

在任意宽度 $\le 1/\lceil\sqrt{N}\rceil$ 的频格上积分后能量不超过 $N^{1/2 - 28\rho} \ll N^{1 - a^3/10}$（已形式化为 `smoothedWeight_deep_cell_le`）。

---

### 5.2 真预筛素数项、物理平滑项与换筛三素因子项的深次弧频格界

> **对应已核验模块**：[ChenShortTargetPresieveCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetPresieveCells.lean)、[ChenShortTargetMangoldtCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetMangoldtCells.lean)、[ChenShortTargetRawDeepCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetRawDeepCells.lean)

固定加数区间 $I = (\lfloor N/2 \rfloor, N] \cap \mathbb{N}$，短窗尺度 $B = \lceil\sqrt{N}\rceil$，小幂参数 $g = \lfloor N^{a^3/100} \rfloor$，厚弧参数 $L = 6D$、$Q = \lceil N^{15a^3} \rceil$、$A = \lfloor N^{1/2 - 25a^3} \rfloor$。定义深次弧集合 $\Omega = \mathrm{Outside}(N, Q, A)$ 为单位圆去掉厚弧族 `chenThickArcs (6 * D) Q A`：

$$
\left\| \alpha - \frac{b}{r} \right\|_{\mathbb{R}/\mathbb{Z}} \le \frac{\min(1, L/r)}{A}, \qquad 1 \le r \le L Q,\quad 0 \le b < r.
$$

1. **有理平移不变性与预筛 Cauchy–Schwarz 展开（`presieve_fourier_cell_le`、`combination_energy`）**：
   若 $\alpha \in \Omega$，对任意 $v \le L = 6D$ 及 $j \bmod v$，由 Dirichlet 逼近取 $t = \alpha + j/v$ 的既约有理逼近 $b/q$（$q \le A$，$|t - b/q| \le 1/(qA)$）。若 $q \le Q$，则 $\|\alpha - (bv - jq)/(vq)\| \le 1/(qA) \le \min(1, L/(vq))/A$ 且 $vq \le LQ$，与 $\alpha \in \Omega$ 矛盾！故每个平移频率 $t = \alpha + j/v$ 自动满足深次弧有理逼近条件 $Q < q \le A$。对线性组合 $\sum c_i f_i$ 应用
   $$
   \int_J \left|\sum_i c_i f_i(t)\right|^2 dt \le \Bigl(\sum_i |c_i|\Bigr) \sum_i |c_i| \int_J |f_i(t)|^2 dt,
   $$
   真实预筛 `paperPreSieve` 在频格 $L^2$ 能量上至多引入因子 $(4DM)^2 \ll N^{a^3/50} \log^2 N$。

2. **真素数项 `vonMangoldt` 的深次弧频格界（`vonMangoldt_power_deep_cell_le`、`vonMangoldt_deep_cell_of_presieve_sep`）**：
   在小幂尺度 $g = \lfloor N^{a^3/100} \rfloor$ 实例化三阶 Heath-Brown 分箱估计，两个前缀相减截取区间 $I$，再补回真素数幂 $p^k \le N$（$k \ge 2$，点数 $\ll \sqrt{N}\log N$，单频格能量 $\ll \sqrt{N}\log^4 N$），无条件得到 `vonMangoldt` 在 $(Q, A)$ 深次弧单频格上的 $\frac{1}{16} N^{1 - a^3/20}$ 上界；乘回 $(4DM)^2$ 后仍保有 $N^{1 - a^3/40}$ 级别幂节省。

3. **非对称双线性频带与换筛三素因子项 `tripleLambda`（`bilinear_band_deep_cell_le`、`tripleLambda_deep_cell_le`）**：
   设 $A_1 = \lceil N^{1/10} \rceil$，$B_1 = \lceil N^{1/3 - a} \rceil$。在区间 $I$ 上，上游 `triple_convolution_error` / `triple_cube_error` 将换筛三素因子惩罚项表示为两个受限 Dirichlet 卷积 `tripleSingleton * largePair` 与 `(highPrime * highSquare)/3` 加上稀疏高次幂/粗糙平方误差（由 `rough_squares_count` / `cube_count` 控制）。在两个卷积中，第二因子非零时下标至少为 $B_1^2$，迫使第一因子下标 $m$ 落在严格非对称带
   $$
   N^{1/10} \le m \le N / B_1^2 \le N^{1/3 + 2a} \le N^{1/2 - 2a^3}.
   $$
   按二进区间 $[M, 2M)$ 分箱后调用 `local_bilinear_rational_energy`（物理长度 $h \asymp \sqrt{N}$，频宽 $1/\lceil\sqrt{N}\rceil$），单箱缩放因子为
   $$
   \frac{M + q\log(2q)}{h} + \frac{1}{q} + \frac{\log(2q)}{M} \ll N^{-a^3},
   $$
   给出 `convBand` 在任意子区间上的 $16 N / g^{38}$ 频格界（`bilinear_band_deep_cell_le`）。再由 `triple_density_normalizer` 知密度归一化倒数在 $I$ 上单调非负且不超过 $K_a \log N$，用单调权重有限 Abel 求和引理 `increasing_weight_cell_L2_le` 去除密度权（仅乘 $(2 K_a \log N)^2$），并处理平移 $n \mapsto n+2$ 的至多两个边界点，无条件证出 `tripleLambda_deep_cell_le`。

4. **Fejér 核交叉相关解释（背景原理）**：
   若需要从深次弧单频格能量导出中段平移自相关和，对非负 Fejér 核 $K_{2B}(s) \ll \min(B, (B\|s\|^2)^{-1})$ 展开双重积分可得
   $$
   \sum_{|h| < B} |C_\Omega(h)|^2 \le 2 \|\widehat{Y}\|_2^2 \sup_y \int_\Omega K_{2B}(x - y) |\widehat{P}(x)|^2 dx,
   $$
   而在当前主干 [ChenShortTargetMaskedBessel.lean](../lean/Conjectures/Goldbach/ChenShortTargetMaskedBessel.lean) 中，我们更直接地通过平移局部 Bessel 不等式 `masked_product_window_bessel` 将 $\sup_{\alpha \in Z_3} \int_{\alpha}^{\alpha + 1/B} |\widehat{F}(t)|^2 dt \le N^{1 - 2c}$ 一步转化为每个短窗 $[s, s+B]$ 的卷积均方与例外数幂次上界，省去了中间自相关拆分损耗。

---

### 5.3 粗模型三分法与平衡半素数双侧 Heath-Brown 频格界

> **对应已核验模块**：[ChenShortTargetBalancedCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedCells.lean)、[ChenShortTargetCramerTrichotomy.lean](../lean/Conjectures/Goldbach/ChenShortTargetCramerTrichotomy.lean)、[ChenShortTargetBalancedTypeII.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedTypeII.lean)、[ChenShortTargetBalancedRoughCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedRoughCells.lean)

在消去真素数、`tripleLambda` 与 `smoothedWeight` 后，`chen_cramer_deep_cells_of_cramer_only` 将两个分支统一化归为 $P$-粗数指示模型 `cramer P`（$P = \lceil N^a \rceil$）。取阈值 $U = N^{2/5}$，因 $U^3 > N$，区间 $I = (\lfloor N/2 \rfloor, N]$ 上的每个 $P$-粗整数 $n$ 精确落入以下三个互斥分支之一（`rough_minFac_trichotomy`、`cramer_eq_trichotomy_sum`）：

1. **大素数分支 `indPrime`（$n$ 为素数）**：因 $n > N/2 \ge P$，只需用离散变差 / Abel 求和从已有 `vonMangoldt` 深次弧频格界剥离光滑权 $1/\log n$，由 `indPrime_deep_cell_le` 无条件消去。
2. **中等最小素因子合数分支 `indMed`（$n = p r$，$P \le p \le N^{2/5}$，$r \ge 2$，$p = \mathrm{minFac}(n) \le \mathrm{minFac}(r)$）**：分解唯一。取周期 $K = 2N + 1$，将序约束 $1_{\mathrm{minFac}(r) - p \in [0, N]}$ 在 $\mathbb{Z}/K\mathbb{Z}$ 上作完整离散 Fourier 展开，非零频率系数模长 $\le \frac{1}{2\min(j, K-j)}$，$\ell^1$ 范数为 $O(\log N)$；每个频率精确分离为 $p$ 相位与 $r$ 相位之积，按 $p \in [M, 2M) \subseteq [P/2, N^{2/5}]$ 分箱后直接接入 `bilinear_band_deep_cell_le`，由 `indMed_deep_cell_le` 无条件消去。
3. **窄壳层平衡半素数分支 `indBal`（$n = p_1 p_2$，$p_1, p_2 > N^{2/5}$ 均为素数，允许 $p_1 = p_2$）**：
   - **素数幂误差剥离（`indBal_prefix_of_mangoldtTail_conv`）**：将 $1_{v > U,\, v\text{ prime}}$ 替换为 $1_{v > U} \Lambda(v)/\log v$，对角平方项仅含 $O(\sqrt{N})$ 个整数，含高次素数幂因子 $p^k > U$（$k \ge 2$）的合数个数不超过 $N \sum_{p^k > U, k \ge 2} p^{-k} \ll N U^{-1/2} \log N = O(N^{4/5} \log N)$，全频 Parseval 能量 $O(N^{4/5 + o(1)})$。
   - **双侧三阶 Heath-Brown 分箱展开（`mangoldtTail_eq_sum_active_tailBox`）**：对两个大因子 $v_1, v_2$ 同时应用短 Möbius 截断 $\lfloor N^{1/3} \rfloor$ 的三阶 Heath-Brown 恒等式，共产生 $O((1 + \log N)^{12})$ 个至多 12 变量的二进箱，并按 `typeII_or_two_large`（小阈值 $N^{a^3/5}$ 或 $G^{90}$，大阈值 $U = N^{2/5}$）分类：
     - **情形 A：含中等子积的 Type II 箱（`weighted_typeII_box_conv_cell_le`）**：存在变量子集乘积 $m$ 落在 $[N^{a^3/5}/2, 2^{12} N^{2/5}]$，余变量积记为 $k$。两个附加权重 $1_{v_i > U}/\log v_i$ 横跨 $m, k$，取精细格点尺度 $L = N^3$、$z_j = \lfloor L \log x_j \rfloor$、周期 $K = \lceil 20 L \log(2N) \rceil$，以 $\mathbb{Z}/K\mathbb{Z}$ 上的阶跃倒数函数
       $$
       w(s) = \begin{cases} L/s, & s > \lfloor L \log(\lfloor U \rfloor + 1/2) \rfloor, \\ 0, & \text{其余} \end{cases}
       $$
       逼近原权（逐点误差 $O(N^{-3})$）。因 $w$ 在圆周上的高度与总变差均为 $O(1/\log N)$，其归一化周期 DFT 满足 $|\widehat{w}(j)| \ll \frac{1}{\log N \cdot \min(j, K-j)}$，从而**总 $\ell^1$ 范数 $\sum_j |\widehat{w}(j)| = O(1)$ 无对数损失**（`periodicDFT_inversion`、`stepReciprocal_dft_l1_le`）！每对模式拆成纯变量乘积 $c(m) b(k)$，接入 `bilinear_cell_log_saving` / `local_bilinear_rational_energy` 即获幂次节省。
     - **情形 B：双光滑大变量残差箱（`weighted_smoothRectangle_scaled_saving`、`weighted_residual_pair_conv_cell_le`）**：所有小变量下端点之积 $< G^{90}$（实际小因子总积 $s = s_1 s_2 \le 2^{12} G^{90}$），两侧原因子 $v_1, v_2 > U$ 各自恰含一个光滑大变量 $x, y > U$（超出短 Möbius 支撑，纯系数为 $1$ 或 $\log$）。固定小变量后，用二维有限 Abel 求和消去单调权 $1/\log(s_1 x)$ 与 $1/\log(s_2 y)$，还原为二进矩形与双曲线 $xy \le C/s$ 的交集，在缩放频率 $s t$ 上应用 `rectangle_scaled_saving`，对 $s$ 求和后仍获强幂次节省。

合并以上全部分支，得到 **`chen_cramer_deep_cells_unconditional`**：对 `tri = false` 与 `tri = true`，`chenRawCramerDefect` 在 `Outside N ⌈N^(15*a^3)⌉₊ ⌊N^(1/2 - 25*a^3)⌋₊` 上任意长 $\le 1/\lceil\sqrt{N}\rceil$ 频格的 $L^2$ 积分最终不超过 $N^{1 - a^3/200}$。

---

### 5.4 早期阶段性里程碑与长窗/同余/色散进展记录

为保持项目历史脉络完整，归档此前在同分支上已独立通过 Lean `4.36.0` 核验的阶段性成果：
- **对数幂次短窗口的全起点双陈正密度**：从早期 $H (\log X) \ge K X$ 逐步推进至 $H (\log X)^{18} \ge K X$（`chen_log_power_window_exceptions`）、$H (\log X)^{36} \ge K X$（`chen_log_power_thirtysix_window_exceptions`）及 $\log^{38} X$ 模块（`3340e21e`），无条件证明每个该尺度窗口内 $|E(X, H)| \le (1/6 - \eta) H$。
- **逐目标“一真陈素数 + 双反射粗数”下界**：从 `chen_four_rough_thirtysecond_main`（四平移 $> X^{1/32}$ 粗数，匹配上游 `Cut90f9a9b237a5081da46c5905` 首项假设）推进至 `chen_prime_with_two_rough_translates`、`chen_prime_with_log_rough_translates`、`chen_prime_with_stretched_rough_translates`（$z \le \exp((\log x)^{1/4})$）以及固定幂粗度 `chen_prime_with_power_rough_translates`（每个 $n \equiv 4 \pmod 6$ 至少有 $c x / \log^4 x$ 个真陈素数 $p$ 使 $n-p, n-p+2$ 最小素因子均 $> x^{1/D}$）。
- **窗口内素数模数同余分布与二阶矩**：`chen_true_local_pairs_outside_few_prime_moduli`、`chen_pair_progression_second_moment` 与 `chen_rich_targets_in_most_prime_classes` 控制除至多 $C (\log x)^{24}$ 个坏素数模外每个剩余类中的不同可表目标数。
- **全区间双陈幂节省向长窗与典型起点的传递**：基于上游 `ChenCoprimeShiftProducts` 全区间 $O(X^{1-\eta})$ 例外界，在 `ChenShortTargetGlobal.lean` 中核验了对所有 $H \ge X^{1-\eta/2}$ 长窗及 $[X, 2X]$ 中除 $O(X^{1-\eta/2})$ 个起点外所有短窗的 $H^{1-\eta/4}$ 例外界。

---

## 6. 上游新引理调研与模块导入兼容性矩阵

已对 `upstream/main`（至 `7c8c923af`）及并行调研会话整理的新引理库完成代码审计与 Lean `4.36.0` 实测导入核验：

### 6.1 可直接复用的核心上游资产

| 上游模块 | 关键定理 / 工具 | 对本题剩余步骤的作用 |
| --- | --- | --- |
| `Conjectures.Goldbach.ChenCoprimeShiftProducts` | `twisted_model_windows`、`primitive_model_approximation`、`window_factor_estimate`、`conductor_spectral_envelope`、`smoothing_uniform`、`smoothing_scales`、`lifted_gauss_one` | Gap 2 中 `E₀` 全测度集归约不等式、厚弧 Gauss 展开与低导子（$d_1 \le R^4$）低纵坐标扭曲主弧逼近 |
| `Conjectures.Goldbach.ChenCoprimeShiftProducts` | `rosser_kernel_removal`、`band_removal_fourier`、`whole_main_fourier`、`choose_modulus_split`、`split_sieve_typeII`、`prime_sieve_typeI` | Gap 3 中 `mainDefect` 窄核 $L^\infty$ 界、`highChars Y` 原始导子下界 $> Y \approx N^{a^4}$ 提取与深次弧 Type I / Type II 二分法 |
| `Conjectures.Goldbach.DynThinWindowExceptions` | `Vmn.Thin_Vwf`（短区间/对偶频带零点谱 $L^2$ 能量定理）、`V1eq.Thin_family_three`（近 1 零点密度界 $O((Q^2 T)^{12\delta/5} (\log QT)^{20})$）、`Vm1.Thin_Vo4`（无零点区） | Gap 2 中高纵坐标 $T \approx N^{1/2 + 26 a^3}$ 主体零点的全局 $L^2$ 幂节省与近 1 零点计数 |
| `Conjectures.Goldbach.BeaumontOneSidedHoleCluster` | 短窗一侧空洞聚束估计（内部已传递导入 `DynThinWindowExceptions`） | 与 `ChenCoprimeShiftProducts` 零冲突共存 |
| `Conjectures.Cuts.Task5f859b375754df9a135c4965` | `S_near_glob`、`norm_pair_arc_integral_dirichlet`、`eventually_pow_high_primeSum_cells` | 普通素数对平方根短窗幂次例外界中厚弧 Dirichlet 特征积分与零点谱拼装模板 |
| `Conjectures.Goldbach.GmDirichletZeroCount` | 小高度（$T < 2$）显式公式与 Siegel 例外特征隔离结构 | 低分母主弧实特征 Siegel 零点分类处理的架构参考 |

### 6.2 实测导入兼容性与冲突黑名单

1. **安全共导入集合（已用 Lean `4.36.0` 实测 `rc=0` 通过）**：
   ```lean
   import Conjectures.Goldbach.ChenCoprimeShiftProducts
   import Conjectures.Goldbach.BeaumontOneSidedHoleCluster
   import Conjectures.Goldbach.DynThinWindowExceptions
   ```
   以上三者与现有 `ChenShortTarget*.lean` 主干完全兼容，无任何命名空间或全局常量冲突。

2. **严禁共导入 / 禁用模块黑名单**：
   - ❌ `Conjectures.Goldbach.DyadicCellShortPrimeFloor`：与 `DynThinWindowExceptions` 共导入时报环境冲突（两者通过不同路径重复引入 `OAI.Ostmann.V1t7`，源自 `FrontierSkirtPolylogModuli`）。若需其中单个短 Dirichlet 多项式引理，应将独立引理内联，切勿直接 `import`。
   - ❌ `Conjectures.Goldbach.BinaryShiftExceptionUnion`（及 `Taskc498ad5f91db46b6f87b2554`）：与 `LowSkirtFromShortProgressions` 冲突（重复声明 `GoldbachGRHWindow.primeLog`）。
   - ❌ `ResearchSupport.GRH`：被官方 `tools/goldbach.py` 静态门禁明确禁止导入。

---

## 7. 关键数学障碍排查记录（防踩坑指南）

在准备合龙 Gap 2（`ChenShortCramerComparison`）时，我们通过精确核算指数发现了**三条足以推翻朴素 `ChenShortCramerThreeZone` 路线的硬性数学反例/障碍**。后续接续证明时务必避开这些陷阱：

### 陷阱 1：厚弧 `W_thick` 的真实宽度与谱高度远超全区间主弧
在已证定理 `chen_cramer_deep_cells_unconditional`（[ChenShortTargetBalancedRoughCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetBalancedRoughCells.lean) 第 1577–1589 行）中，参数固定为：
- $\rho := a^3$，$D := \lfloor \exp(\mathrm{betaDepth}(N,a)) \rfloor \le N^{a^3/100}$，
- $Q := \lceil N^{15\rho} \rceil$，$A := \lfloor N^{1/2 - 25\rho} \rfloor$，
- `W_thick = chenThickArcs (6 * D) Q A` 覆盖分母 $q' \le 6DQ \le N^{16 a^3}$，单弧半宽为 $\frac{\min(1, 6D/q')}{A} \asymp \frac{N^{-1/2 + 25 a^3}}{q'}$。

因此，驻相共振零点的纵坐标最高可达 $T \asymp q' \cdot \frac{N}{q' A} \asymp N^{1/2 + 25 a^3}$（总谱高度 $T_{\max} \approx N^{1/2 + 26 a^3}$），而非全区间证明中窄主弧半径 $R^5/N \approx N^{-1 + 5a^3}$ 对应的低高度 $T \le R^9 = N^{9a^3}$。

### 陷阱 2：中高导子近 1 零点否证朴素的全局 $Z_2$ 积分界 $N / (\log N)^{10}$
`ChenShortTargetMaskedBessel.lean` 中的充分条件接口 `ChenShortCramerThreeZone` 要求在整个中间频区 $Z_2 = W_{\mathrm{thick}} \setminus Z_1$ 上满足**全局** $L^2$ 界 $\int_{Z_2} \|\widehat{F}\|^2 \le N/(\log N)^{10}$。
- **反例**：考虑一个原始导子 $d_1 \asymp N^{5 a^3}$、位于 $\rho_1 = 1 - O_a(1/\log N) + i N^{1/4}$ 的假想零点（完全不违反 Vinogradov–Korobov 或 Page–Landau 无零点区）。因 $d_1 > R^2 = N^{2 a^3}$ 且 $|\operatorname{Im}\rho_1| = N^{1/4}$，其共振峰严格落在窄弧核 $Z_1$ 之外、厚弧 $W_{\mathrm{thick}}$ 之内，且在 $W_{\mathrm{thick}}$ 上产生 $\asymp \frac{d_1}{\varphi(d_1)^2} \cdot d_1 \cdot e^{-O_a(1)} N \asymp e^{-O_a(1)} N$ 的全局 $L^2$ 能量，**不可能**被压到 $N/(\log N)^{10}$！
- **正解**：单个高导子零点在**单条**有理弧 $b'/q'$（$d_1 \mid q'$）上的 Gauss 权重仅为 $\frac{d_1}{\varphi(q')^2} \le \frac{2}{d_1} \ll N^{-5 a^3}$！由于厚弧两两间距 $\ge Q_{\max}^{-2} \ge N^{-32 a^3} \gg 1/\sqrt{N}$，每个宽 $1/\lceil\sqrt{N}\rceil$ 的频格至多命中**一条**厚弧，因此在单频格上的局部 $L^2$ 能量具有强幂次节省，应当并入局部 Bessel 的 **$Z_3$（单频格控制区）**，而非强求全局 $Z_2$ 积分！

### 陷阱 3：$R^2 < q' \le Q$ 上的主特征 Buchstab 常数偏移产生 $\asymp C(a) N \log N$ 全局能量
固定筛指数 $0 < a \le 1/40200$ 并令 $N \to \infty$ 时，`rawModelDifference` 在主特征 $d_1 = 1$ 上的区间均值并非 $o(1)$，而是收敛到非零 Buchstab 差常数：

$$
\frac{1}{N/2} \sum_{n \in (N/2, N]} \bigl(\Lambda(n) - \mathrm{cramer}(\lceil N^a \rceil, n)\bigr) \longrightarrow c_0(a) = 1 - e^\gamma \omega(1/a), \qquad |c_0(a)| \asymp e^{-1/a} > 0.
$$

- 在 $q' \le R = \lceil N^{a^3} \rceil$ 上，`smoothedWeight` 中 $g(q') = 1$ 精确抵消了该主特征常数；
- 但在 **$R^2 < k \le Q$**（即 $N^{2a^3} < k \le N^{15a^3}$）的无平方因子分母上，$E_0$ 的 Farey 求和已截断为零，而 Ramanujan 和在 $|\beta| \le 1/N$ 上给出确定性主项 $|\widehat{1_I f_{\mathrm{rough}}}(b'/k + \beta)| \asymp |c_0(a)| \frac{N}{\varphi(k)}$。对所有无平方因子 $k \in (R^2, Q]$ 及 $(b', k)=1$ 积分求和后，全局 $L^2$ 能量精确为
  $$
  \sum_{\substack{R^2 < k \le Q \\ \mu^2(k)=1}} \varphi(k) \cdot \frac{|c_0(a)|^2 N^2}{\varphi(k)^2} \cdot \frac{1}{N} = |c_0(a)|^2 N \sum_{\substack{R^2 < k \le Q \\ \mu^2(k)=1}} \frac{1}{\varphi(k)} \asymp_a N \log N \gg \frac{N}{(\log N)^{10}}!
  $$
- 同时**不能**盲目修改 `E₀` 的平滑截断阶 $R$：上游主筛定理硬编码了 `R = ⌈N^(a^3)⌉₊` 与 `H_sm = N / R^4` 的精确 `E₀`。
- **正解**：同样按分母阈值 $N^{a^6} \ll R$ 分治！当 $q' \ge N^{a^6}$ 时，在单条弧 $b'/q'$ 上主特征或小导子项的权重为 $1/\varphi(q')^2 \ll N^{-2 a^6 + o(1)}$，**单频格局部 $L^2$ 能量不超过 $N^{1 - 1.9 a^6}$**，直接并入 $Z_3$ 局部 Bessel 即可完美绕开跨弧累加的 $\sum \varphi(k)/\varphi(k)^2 \sim \log N$ 发散！

---

## 8. 剩余三步无条件完整技术路线图（后续接续指南）

基于现有 16 个已核验主干模块，距离整个冻结命题无条件得证仅剩以下三个明确步骤：

### 8.1 Gap 2：直接闭合短窗 Cramér 比较 `ChenShortCramerComparison`

不经过过强的单一函数 `ChenShortCramerThreeZone`，直接按弧分母阈值 $Q_{\mathrm{low}} := \lfloor N^{a^6} \rfloor \ll R = \lceil N^{a^3} \rceil$ 拆分厚弧，证明 `ChenShortTargetTransfer.ChenShortCramerComparison`（输入 `chen_short_weak_boxes_of_log_comparisons`）：

1. **物理平滑项 `E₀` 到 `f_rough` 的任意可测集 $S \subseteq [0,1]$ 归约引理**：
   - 将 $E_0 = \mathrm{smoothedWeight}(R^2, H_{\mathrm{sm}}, g, I, f_{\mathrm{rough}})$（$H_{\mathrm{sm}} = \lfloor N/R^4 \rfloor \approx N^{1 - 4a^3}$）延拓为全整数卷积 $E_{\mathrm{all}} = (1_I f_{\mathrm{rough}}) *_{\mathbb{Z}} \mathrm{shortArcKernel}$，支撑落在 $[N/2 - H_{\mathrm{sm}}, N + H_{\mathrm{sm}}]$。
   - 在频域有 $\widehat{E_{\mathrm{all}}}(\alpha) = \widehat{1_I f_{\mathrm{rough}}}(\alpha) \cdot \mathrm{smoothingMultiplier}(R^2, H_{\mathrm{sm}}, g, \alpha)$，由上游 `smoothing_uniform` 与 `smoothing_scales` 知逐点 $|\mathrm{smoothingMultiplier}(\alpha)| \le 2$。
   - 在两侧边界 $[N/2 - H_{\mathrm{sm}}, N/2] \cup (N, N + H_{\mathrm{sm}}]$（至多 $2 H_{\mathrm{sm}} + 2$ 个整数）上，由 `window_factor_estimate` + `twisted_model_windows` + `conductor_spectral_envelope` 得逐点 $|E_{\mathrm{all}}(n)| \le N^{a^3/50}$，Parseval 给出全圆周边界能量 $\le 6 N^{1 - 3.9 a^3}$。
   - 于是对**任意**可测集 $S \subseteq [0,1]$ 及预筛有理频移 $j/l$，统一成立：
     $$
     \int_S \bigl\|\widehat{1_I E_0}(\theta + j/l)\bigr\|^2 d\theta \le 8 \int_S \bigl\|\widehat{1_I f_{\mathrm{rough}}}(\theta + j/l)\bigr\|^2 d\theta + 12 N^{1 - 3.9 a^3}.
     $$
   - 同时 `rawModelDifference - roughModelDifference` 支撑在 `properPowers N`（$\ll \sqrt{N}\log N$ 个点），全局 $L^2$ 能量 $\le N^{3/5}$。

2. **高分母厚弧 $N^{a^6} \le q' \le 6DQ \le N^{16a^3}$（与深次弧合并为广义 $Z_3$ 单频格局部 Bessel 区）**：
   - 厚弧圆周间距 $\ge (6DQ)^{-2} \ge N^{-32a^3} \gg 1/\lceil\sqrt{N}\rceil$，故任何宽 $1/\lceil\sqrt{N}\rceil$ 的频格至多与一条高分母厚弧 $\mathrm{Arc}(q', b')$ 相交。
   - 先用 `presieve_fourier_cell_le` 剥离 `paperPreSieve`（损耗 $\le N^{a^3/45}$），再由上述归约引理将 `E₀` 控制到 `f_rough`，并用 `lifted_gauss_one` 按原始特征 $\chi \pmod{d_1}$（$q' = d_1 k$，$(k, d_1)=1$，$\mu^2(k)=1$）展开加法相位 $e(n b'/q')$：
     - **小导子因子 $d_1 < N^{a^6/3}$**：此时 $k = q'/d_1 > N^{2a^6/3}$，Gauss 权重 $\frac{d_1}{\varphi(q')^2} = \frac{1}{d_1 \varphi(k)^2} \ll N^{-4a^6/3 + o(1)}$，平凡 Parseval 直接给出单频格 $L^2$ 能量 $\le N^{1 - 0.9 a^6}$（彻底解决 $R^2 < k \le Q$ 的 Buchstab 偏移项）。
     - **大导子因子 $d_1 \ge N^{a^6/3}$**：取零点间隙阈值 $\delta_{\mathrm{gap}} := a^6 / 1500$：
       - **主体零点谱**（$1 - \operatorname{Re}\rho \ge \delta_{\mathrm{gap}}$ 或 $|\operatorname{Im}\rho| > N^{3/5}$）：因 $Q_{\max}^2 T \le N^{1/2 + 58a^3} \ll N^{5/9}$，代入 `DynThinWindowExceptions.Vmn.Thin_Vwf` 直接获得**全局** $L^2$ 幂节省 $\le N^{1 - a^6/6000}$；
       - **近 1 零点族**（$1 - \operatorname{Re}\rho < \delta_{\mathrm{gap}}$ 且 $|\operatorname{Im}\rho| \le N^{3/5}$）：由 `V1eq.Thin_family_three` 知全族零点总数 $\le N^{a^6/300}$，而每个零点在单条弧 $b'/q'$ 上的 Gauss 权重 $\le 2/d_1 \le 2 N^{-a^6/3}$，Cauchy–Schwarz 给出单频格局部 $L^2$ 能量 $\le N^{2 a^6/300 - a^6/3} \cdot N \le N^{1 - a^6/4}$。
   - 结合已证的 `chen_cramer_deep_cells_unconditional`，在 $\Omega \cup \bigcup_{q' \ge N^{a^6}} \mathrm{Arc}(q', b')$ 上由 `masked_product_window_bessel` 一步给出幂节省例外界！

3. **低分母厚弧 $1 \le q' < N^{a^6} \ll R = \lceil N^{a^3} \rceil$**：
   - 因 $q' < N^{a^6} \le R$，必有 $g(q') = \mathrm{smoothDenominator}(R, q') = 1$！于是主特征 $d_1 = 1$ 在 `f_rough - E₀` 中乘以因子 $1 - \mathrm{shortMean}(H_{\mathrm{sm}}, \beta)$（模长 $\le \min(2, 2\pi H_{\mathrm{sm}} |\beta|)$），在全部 $q' < N^{a^6}$ 上的 $L^2$ 积分仅为 $O(H_{\mathrm{sm}} \log N) \le N^{1 - 3.9 a^3}$，主特征常数偏移 $c_0(a)$ 被完全抵消。
   - 对低纵坐标区 $|\beta| \le R^5/N$：上游 `twisted_model_windows`（已覆盖全部 $d_1 \le R^4 \approx N^{4a^3} \gg N^{a^6}$）直接给出 $O(e^{-1/a})$ 精度，配合窄弧 Cauchy 核积分控制贡献 $\le \frac{\mu}{2} m (\mathfrak{S}(m)+1)$。
   - 对中高纵坐标区 $R^5/N < |\beta| \le \frac{N^{-1/2 + 25a^3}}{q'}$：素数侧（$\Lambda$）直接复用 `Task5f859b375754df9a135c4965` 的 `S_near_glob` / `norm_pair_arc_integral_dirichlet` + `Thin_Vwf`；粗数侧（`cramer P`，$P = \lceil N^a \rceil$）除去 $\le N^{1-a}$ 个非无平方因子粗数后，按素因子个数 $r \le \lfloor 1/a \rfloor$ 拆为素数壳层乘积（每层 $X_j \ge N^a$），由 Gallagher 带限 $L^2$ 引理转到步长 $h \asymp N^{1/2 - 25a^3}$ 的短区间均方，在 $\operatorname{Re}(s) = 1/2$ 上对光滑素数 Dirichlet 多项式作 Mellin–Plancherel 积分（截断高度 $H_0 = N^{1/2 + 26a^3}$ 满足 $X_j^{1/2}/H_0 \le N^{-a/2} X_j^{1/2}$，各层尺度乘积精确还原 $\prod X_j = N$），结合低导子无零点区 `Vm1.Thin_Vo4`（以及至多一个 Siegel 例外实特征的窄核分离）与 `Thin_Vwf` 闭合剩余积分。

---

### 8.2 Gap 3：闭合短窗主筛缺陷比较 `ChenShortMainComparisonLog`

目标：证明 [ChenShortTargetMaskedBessel.lean](../lean/Conjectures/Goldbach/ChenShortTargetMaskedBessel.lean) 中的 `ChenShortMainComparisonLog`（允许常数中带对数幂因子，已证它与 `ChenShortCramerComparison` 共同推出弱箱结论 `chen_short_weak_boxes_of_log_comparisons`）。

**核心结构简化发现（厚弧零共振性质）**：
审计上游 `ChenCoprimeShiftProducts.lean` 第 35956–36390 行（`rosser_kernel_removal`、`band_removal_fourier`、`whole_main_fourier`）可知：
1. `mainDefect N a` 由有限个带符号 `bandRemovalGap` 组成，每项的筛支撑模数满足 `SieveSplits (A * U) (A * U * L)`（$AU \le N^{1/3 - a/2}$，$AUL \le N^{1/2 - a}$）。
2. 在 `rosser_kernel_removal` 展开中，平滑余数 $r = 1$ 在 `residueWeight R g x n` 与主项 $\sum_{r \in R} g(r)/\varphi(r)$ 之间**逐点恒等相消**；所有剩余项仅来自 $r \in R,\, r > 1$（其最小素因子 $P^-(r) > Y \approx N^{a^4}$），对应的特征集合 `highChars Y (s * r)` 中**每一个特征的原始导子均严格满足 $d_1 > Y \approx N^{a^4}$**！

据此选择专用于 `mainDefect` 的三频区参数 $\delta_{\mathrm{main}} := a^5$（即 $Q_{\mathrm{main}} := \lceil N^{15 a^5} \rceil$，$A_{\mathrm{main}} := \lfloor N^{1/2 - 25 a^5} \rfloor$，$\kappa := a^4 / 32000$）：
- **窄核区 $Z_{1,\mathrm{main}}$**：直接调用上游已证定理 `whole_main_fourier`，得到全频带内一致上界 $\|\widehat{1_I \, \mathrm{mainDefect}}(\theta)\| \le N^{1 - 5\kappa}$。
- **厚弧环带 $Z_{2,\mathrm{main}} = W_{\mathrm{thick,main}} \setminus Z_{1,\mathrm{main}}$**：在**整片**厚弧分母范围 $q' \le 6 D Q_{\mathrm{main}} \ll N^{16 a^5} \ll Y \approx N^{a^4}$ 上，因所有存活特征满足 $d_1 > Y > q'$，**没有任何一个特征满足 $d_1 \mid q'$**！故 $W_{\mathrm{thick,main}}$ 上完全无驻相共振，非驻相分部求和直接给出幂次衰减 $\int_{Z_{2,\mathrm{main}}} \|\widehat{1_I \, \mathrm{mainDefect}}\|^2 \le N^{1 - c}$。
- **深次弧补集 $Z_{3,\mathrm{main}} = \mathrm{Outside}(N, Q_{\mathrm{main}}, A_{\mathrm{main}})$**：对每个 `SieveSplits` 项调用上游 `choose_modulus_split`（`ChenCoprimeShiftProducts.lean:8250`）作二选一分流：
  - **Type II 分支**：可提取落在 $[N^{2a^5}, N^{1/2 - 2a^5}]$ 的双线性因子，直接代入已证的 `bilinear_band_deep_cell_le`；
  - **Type I 分支**：未分出的光滑筛模余因子 $\le N^{4a^5} \ll Q_{\mathrm{main}}$，展开其加法特征平移后直接代入已证的 `vonMangoldt_power_deep_cell_le`（及换筛侧 `tripleLambda` 对应估计）。
  两分支均给出单频格 $L^2$ 幂次节省 $N^{1 - c'}$，直接喂入已证归约器 `chen_main_comparison_log_of_three_zone` 即完成 `ChenShortMainComparisonLog`！

---

### 8.3 Gap 4：单文件整合、洁净室编译与保密提交

1. **剥离 `OpenPrivate` 与旁支代码**：移除开发期模块中使用的 `import Batteries.Tactic.OpenPrivate`（将所需辅助定义/引理按命名空间干净复制或公开化）；用新的 16+N 主干归约链替换当前旧版探索型 [ChenShortTargetWindow.lean](../lean/Conjectures/Goldbach/ChenShortTargetWindow.lean)（当前旧版体积为 `2,055,522` 字节，剔除未被新主干引用的早期探索代码后可显著压缩体积，确保严格满足单文件 $\le 2\text{ MiB} = 2,097,152$ 字节限制）。
2. **洁净室独立核验**：仅挂载仓库标准 `.lake/build/lib/lean`（不挂载包含多模块临时 `.olean` 的辅助目录），用锁定版 Lean `4.36.0` 从头编译单文件 `ChenShortTargetWindow.lean`，确认：
   - 退出码 `0` 且无 `sorry`；
   - `#print axioms` 仅输出 `propext`、`Classical.choice`、`Quot.sound`；
   - 顶层定理签名与 `L-goldbach-chen-short-target-window.json` 冻结命题逐字匹配（SHA-256 `b2f0ecd7d0879c9d89bc3a10c78c397b236d367777d42a3569acad34583bf74d`）。
3. **静态门禁与保密提交**：通过 `tools/goldbach.py` 静态检查后，使用 `python tools/goldbach.py submit` 保密直传单文件核验（正式 `ACCEPTED` 前不向 `upstream` 提 PR）。

---

## 9. 本地编译复现与静态门禁速查

### 9.1 锁定版 Lean 单模块核验命令模板

```bash
LEAN_PATH="/home/enc3l/Project/GDBH/goldbach-fork/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/Cli/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/batteries/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/Qq/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/aesop/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/importGraph/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/plausible/.lake/build/lib/lean:/home/enc3l/Project/GDBH/goldbach-fork/.lake/packages/mathlib/.lake/build/lib/lean" \
/home/enc3l/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean \
  /home/enc3l/Project/GDBH/goldbach-fork/lean/Conjectures/Goldbach/ChenShortTargetBalancedRoughCells.lean
```

### 9.2 工程与静态门禁注意事项

1. **`tools/goldbach.py` 静态守卫规则**：`lean/` 下的提交文件严禁出现双引号字符串字面量 `"`、法文书名号 `«»`、取模运算符 `%`（须改写为 `Nat.mod`）、`#[a-z_]{2,}` 指令（如 `#check` / `#eval`）以及 `native_decide` / `bv_decide`。
2. **选项位置规范**：`set_option maxHeartbeats ...` 与 `set_option maxRecDepth ...` 必须置于 `/-- ... -/` 文档注释**之前**，否则 Lean 4 解析器报错。
3. **高次幂线性算术超时防护**：上下文中含 `g ^ 1000`、`g ^ 2000` 等大指数项时，一律使用 `linarith only [...]` / `nlinarith only [...]` 显式限定假设集，避免预处理器展开高次幂引发超时。
