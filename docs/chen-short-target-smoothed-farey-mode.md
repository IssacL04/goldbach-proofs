# 平方根窗里平滑项的单个 Farey 频率

以下是针对 `chenRawCramerDefect` 中真实 `smoothedWeight` 的有限估计。它在任意频率和任意输入窗上成立，可以在靠近一个小分母有理数时保留该频率，统一控制其余频率。本文给出纸面证明。[真实原始卷积及其参数](../lean/Conjectures/Goldbach/ChenShortTargetSpectrum.lean)

## 任意有限窗上的估计

令 \(I\) 为有限整数区间、\(u:I\to\mathbb C\)、\(|u|\le U\)。取整数 \(T\ge0\)、\(Q\ge1\)。\(\mathcal F_Q\) 为 \([0,1)\) 中分母至多 \(Q\) 的既约 Farey 分数。设 \(g_q\) 满足 \(|g_q|\le1\)，\(e(x)=\exp(2\pi i x)\)，并令

\[
 E(n)=\frac{1}{2T+1}\sum_{\xi=c/q\in\mathcal F_Q}g_q
       \sum_{m\in I,\ |n-m|\le T}u(m)e((m-n)\xi).
\]

上游 `shortArcKernel` 中的相位为 \(e((T-j)\xi)\)，`smoothedWeight` 限制 \(m+j=n+T\)。两者恰好给出这里的 \(e((m-n)\xi)\)。真实选择是 \(Q=R^2\)、\(T=\lfloor N/R^4\rfloor\)、\(g_q=\texttt{smoothDenominator}(R,q)=\texttt{chenBump}(\log q/\log R)\)。由 `smooth_denominator_bounded` 有 \(|g_q|\le1\)。在这层求和中，唯一的统一分母是 \(2T+1\)，每个既约分数计一次。[核与 `smoothedWeight` 定义](../lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean)

令 \(J\) 是至多有 \(B\) 个连续整数的区间，\(B\ge1\)。允许先将 \(J\) 与另一个整数区间相交，也允许空交。给定 \(\alpha\in\mathbb R/\mathbb Z\)，任取最近的 \(\xi_*\in\mathcal F_Q\)。记 \(E_*\) 为只保留 \(\xi_*\) 的同一卷积，\(\Delta=\|\alpha-\xi_*\|_{\mathbb R/\mathbb Z}\)，\(L=(2T+B)/(2T+1)\)。有

\[
 \left|\sum_{n\in J}(E(n)-E_*(n))e(\alpha n)\right|
 \le L U Q^2(1+\log Q^2),                                      \tag{1}
\]
\[
 \left|\sum_{n\in J}E(n)e(\alpha n)\right|
 \le LU\left[\min\{B,(2\Delta)^{-1}\}+Q^2(1+\log Q^2)\right].    \tag{2}
\]

当 \(\Delta=0\) 时，方括号第一项取 \(B\)。(1) 在 \(Q=1\) 时左端为零。

**证明。** 固定输入 \(m\) 和一项 \(\xi\)。允许的 \(n\) 构成区间 \(J\cap[m-T,m+T]\)，故相应几何和的绝对值至多为 \(\min(B,1/(2\|\alpha-\xi\|))\)。这里用了 \(|\sin(\pi t)|\ge2\|t\|\)。有贡献的 \(m\) 至多 \(2T+B\) 个，这给出 \(LU\) 因子，同时处理两端截断。不同 Farey 分数的圆周距离至少为 \(Q^{-2}\)，因而按距 \(\alpha\) 排序的第 \(k\ge2\) 项距离至少为 \((k-1)/(2Q^2)\)。这是因为长度 \(2r\) 的圆弧至多容纳 \(1+2rQ^2\) 个点。现有 `farey_indices_card` 给出总项数至多 \(Q^2\)。对 \(k\ge2\) 求和，以 \(1+\log Q^2\) 控制调和和即得 (1)，补回最近一项得 (2)。以上步骤对任意输入 \(u\) 成立。[上游 Farey 圆周分离定理](../lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean)

## 乘真实预筛及平移

真实参数为 \(0<a\le1/40200\)、\(\rho=a^3\)、\(R=\lceil N^\rho\rceil\)、\(B=\lceil\sqrt N\rceil\)。对充分大的 \(N\)，\(B\le T+1\)，所以 \(L\le2\)。真实输入是受 \(I=(N/2,N]\) 截断的 `roughModelDifference`。上游 `difference_height` 及其完全幂掩码给出 \(U\le N^\eta\)，其中 \(\eta>0\) 可以任取、随后固定。`modelArgument` 和 `preArgument` 分别给出 0 或 2 的平移，换元只乘单位相位；\(1_I\) 把输出窗再与一个区间相交。

写 \(D=\lfloor N^{\rho/100}\rfloor\)、\(M=\texttt{modelNorm}(\texttt{modelLevel}(a^4,N))\ll\log N\)。`beta_pre_weight_identity` 与 `beta_divisor_bound` 将两个布尔分支的预筛写成 \(M\sum_{d\le D}\lambda_d 1_{d\mid n+c}1_{(n+c,6)=1}\)，其中 \(c=0\) 或 2、\(|\lambda_d|\le1\)。该等式的输入 \(202\,\texttt{betaWidth}\le\texttt{betaDepth}\) 在这些参数下对充分大的 \(N\) 成立。若 \((d,6)>1\) 则相应项为零，否则该掩码只是模 \(6d\) 的两个剩余类。用离散 Fourier 展开每一类，每个剩余类的系数绝对值之和为 1。因此总系数绝对值至多 \(2MD\)，涉及频移 \(j/v\)，其中 \(v\le6D\)。对每个频移在 (1) 中保留其自己的最近 Farey 项，余项在**每一个**输出窗及每一个 \(\alpha\) 上的绝对值至多

\[
 4MDU R^4(1+\log R^4).                                        \tag{3}
\]

这些最近项由各频移决定，不要求合并成同一项。[上游真实 beta 展开与归一化](../lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean)

例如取 \(Y\ge6DR^2\)。若 \(\|s\alpha\|>Y/B\) 对每个整数 \(1\le s\le Y\) 成立，则对任一 \(v\le6D\)、\(q\le R^2\) 有 \(\|\alpha+j/v-c/q\|>Y/(qvB)\ge Y/(6DR^2B)\)。用 (2) 得到包括最近项在内的统一界

\[
 \left|\sum_{n\in J}1_I(n+c_1)E(n+c_1)\,\beta_t(n+c_2)e(\alpha n)\right|
 \le 4MDU\left[3DR^2 B/Y+R^4(1+\log R^4)\right].             \tag{4}
\]

取 \(Y=N^{4\rho}\)、\(\eta=\rho/10\)，由 \(D\le N^{\rho/100}\)、\(R\ll N^\rho\)、\(M\ll\log N\)、\(B\asymp\sqrt N\)，(4) 对充分大的 \(N\) 为 \(O_a(BN^{-\rho})\)。因此这里的平滑项在平方根长度上确实有幂次节省。较宽的固定深次弧与完整 Fourier 频格的交叉相关估计见[同项目的预筛频格推导](chen-short-target-true-presieve-deep-cells.md)。

## 其余项的核对范围

- 真素数与切换三素因子项在同项目的深次弧频格笔记中有独立的原始上游估计。MRSTT 的 Type I、Type II、Type I₂ 逆定理也提供了另一种证明裸素数固定深次弧节省的方法。切换项的卷积有一个因子处于 \([N^{1/10},N^{1/3+2a}]\)，可以应用其 Type II 分支。[上游频格笔记](chen-short-target-true-presieve-deep-cells.md) · [MRSTT 原文，定理 4.2 与引理 4.4](https://arxiv.org/html/2411.05770v1#S4)
- 对 \(r_P\) 的独立思路是按粗整数的素因子数分解、先按尺寸提取 Type II 因子，再对余下至多两个大素数用 Heath-Brown 恒等式。该思路还需要把所有截断与分箱误差、统一指数及对应频格逐项接上，本文没有完成这部分。
- (1) 对每个小分母保留一个邻近频率，(4) 只覆盖明示的非共振频率。低分母厚弧内的最近频率、真正的 full-level Rosser 权及冻结命题的全部目标窗口仍需估计。
