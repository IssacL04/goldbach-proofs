# 真预筛素数项的深次弧自相关

固定 $0<a\le 1/40200$，令 $\rho=a^3$，$I=(\lfloor N/2\rfloor,N]\cap\mathbb N$。记 $\beta_t(n)=\texttt{paperPreSieve}(N,a,t,n)$，包括定义中的 `modelNorm`。本节研究 `chenRawCramerDefect` 展开中的真实素数项

$$
 P(n)=1_I(n)\Lambda(n)\beta_t(n+2),\qquad
 \widehat P(\alpha)=\sum_n P(n)e(n\alpha),\qquad e(x)=e^{2\pi i x}.
$$

下文所有频率均在 $\mathbb R/\mathbb Z$ 上。所有断言都对充分大的 $N$ 成立，阈值可依赖固定的 $a$。

## 厚弧和局部能量

取上游 `Task5f859b37` 的参数

$$
 H_0=\lfloor\sqrt N\rfloor,\quad G=\lfloor N^{1/2000000}\rfloor,\quad
 Q_0=G^{1000},\quad A=\lfloor H_0/G^{2000}\rfloor,\quad
 D=\lfloor N^{\rho/100}\rfloor,\quad L=6D.
$$

从单位圆去掉所有满足下式的频率，留下 $\Omega$

$$
 \left\|\alpha-\frac{b}{r}\right\|_{\mathbb R/\mathbb Z}
 \le \frac{\min(1,L/r)}{A},\qquad 1\le r\le LQ_0,\quad b\pmod r.
$$

对任意 $\alpha\in\Omega$ 和两个布尔筛权中的任意一个，

$$
 \int_{\alpha}^{\alpha+1/H_0}|\widehat P(t)|^2\,dt
 \ll (D\log N)^2\frac{N}{G^{10}} \ll N^{1-1/250000}. \tag{1}
$$

**原始素数估计。** 上游 `Task5f859b37.eventually_pow_high_primeSum_cells` 允许任意前缀 $C\le3N$。若 $(b,q)=1$、$Q_0<q\le A$ 且 $|\alpha-b/q|\le1/(qA)$，则 `GoldbachMajorArc.primeSum C` 在 $[\alpha,\alpha+1/H_0]$ 的平方积分至多 $12N/G^{10}$。这条定理用普通素数的 $\log p$ 权，声明不含假设 `GoldbachMajorCutoff`。两个前缀相减，用 $|u-v|^2\le2|u|^2+2|v|^2$，得到真区间 $I$ 上的界 $48N/G^{10}$。补回真素幂时，傅里叶和的一致误差为 $O(\sqrt N\log^2 N)$。这是因为 $p^k\le N,k\ge2$ 的底数至多 $\sqrt N$，指数至多 $\log N/\log 2$，且 $\log p\le\log N$。其在一个频格上的平方积分为 $O(\sqrt N\log^4 N)$，可吸收到 $O(N/G^{10})$。[上游原始频格定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1162e3a64f65d103aa033684895382f9a227d73f/lean/Conjectures/Cuts/Task5f859b375754df9a135c4965.lean#L6316)

**真实筛权的平移。** 由于 $202a^4\le a^3/100$，`beta_pre_weight_identity` 可用。设 $M=\texttt{modelNorm}(\texttt{modelLevel}(a^4,N))$。由 `global_cramer_bounds`，$M\ll\log N$。`presieve_expand`、`divisor_fourier` 和 `beta_divisor_bound` 给出等式

$$
 \widehat P(t)=M\sum_{d\le D}\lambda_d\sum_{e\mid6}\mu(e)
  \frac1{v}\sum_{j\bmod v}e(2j/v)\widehat{1_I\Lambda}(t+j/v),
 \qquad v=[d,e]\le6D,\quad |\lambda_d|\le1. \tag{2}
$$

这里 $d$ 从 1 起。固定一对 $d,e$，各相位的系数绝对值之和至多 $M$。全部系数的绝对值之和至多 $4DM$。[真实 β 系数及等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L30889) · [除数 Fourier 公式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L3517) · [移位预筛展开](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L3633)

Dirichlet 逼近给出 $t=\alpha+j/v$ 的既约逼近 $b/q$，满足 $q\le A$ 和 $|t-b/q|\le1/(qA)$。若 $q\le Q_0$，则 $\alpha$ 距有理数 $(bv-jq)/(vq)$ 至多 $1/(qA)$。因为 $v\le L$，有 $1/q\le\min(1,L/(vq))$ 且 $vq\le LQ_0$，这与 $\alpha\in\Omega$ 矛盾。有理数约分只会增大被去掉的半径。故 (2) 的每个平移都可应用上游频格定理。对任意有限系数有

$$
 \int_J\left|\sum c_i f_i\right|^2
 \le \Big(\sum |c_i|\Big)\sum |c_i|\int_J|f_i|^2.
$$

故真实筛权最多损失 $(4DM)^2$。由于 $G\ge N^{1/2000000}/2$ 且 $2\rho/100+1/250000<1/200000$，对数也可吸收，得到 (1)。

## 中等位移的带权绝对和

设 $B=\lceil\sqrt N\rceil$，$J$ 为任意长度 $1/B$ 的频格。由 (1)，$\int_{J\cap\Omega}|\widehat P|^2\ll N^{1-1/250000}$。若交集非空，取其中一列点趋近其左端。每个点右侧长度 $1/H_0$ 的积分满足 (1)，且 $1/B\le1/H_0$，取极限即得。

取任意另一序列 $Y$，假定 $\sum_n|Y(n)|^2\ll N^{1+1/1000000}$。上游的 `beta_sieve_height`、`model_edge_height` 和项目中的 `chen_cramer_defect_subpower` 允许在实际各项或其差上取这个高度。定义

$$
 C_\Omega(h)=\int_\Omega \widehat P(t)\overline{\widehat Y(t)}e(-ht)\,dt.
$$

对真正的中段截止 $D_0=\lfloor BN^{-\rho/4}/8\rfloor$，有

$$
 \sum_{D_0<|h|<B}|C_\Omega(h)|\ll BN^{1-1/1000000}. \tag{3}
$$

证明可直接用非负 Fejér 核 $K_{2B}$。因 $1-|h|/(2B)\ge1/2$ 对 $|h|<B$ 成立，平方和至多为相应 Fejér 加权平方和的两倍。展开双重积分，以 $2uv\le u^2+v^2$ 分开 $u=|\widehat P(x)\widehat Y(y)|$ 和 $v=|\widehat P(y)\widehat Y(x)|$，并交换变量，可得

$$
 \sum_{|h|<B}|C_\Omega(h)|^2
 \le 2\|\widehat Y\|_2^2\sup_y\int_\Omega K_{2B}(x-y)|\widehat P(x)|^2\,dx.
$$

按距 $y$ 的 $1/B$ 格子分开积分，利用 $K_{2B}(s)\ll\min(B,(B\|s\|^2)^{-1})$ 和 $\sum_{k\ge1}k^{-2}<\infty$，上式右端 $\ll B N^{1-1/250000}N^{1+1/1000000}$。Cauchy–Schwarz 给出的节省为 $3/2000000$，放宽便得 (3)。这覆盖展开相关时在 $\Omega$ 上至少有一个因子为真预筛素数的所有项。

## 物理平滑项

同一 $\Omega$ 还控制两个分支中的真实平滑项。令 $R=\lceil N^\rho\rceil$、$T=\lfloor N/R^4\rfloor$，$b=\texttt{roughModelDifference}$。由 `difference_height` 及 rough 掩码的定义，$\|b\|_{\infty,I}\le N^\eta$ 对每个固定 $\eta>0$ 最终成立。把 `smoothedWeight` 与 `shortArcKernel` 的有限和交换，每个 Farey 相位 $c/q$，$q\le R^2$，在物理变量 $n$ 上的系数为

$$
 e(-cn/q) u_{c/q}(n),\qquad
 u_{c/q}(n)=\frac{g_q}{2T+1}\sum_{m\in I,\ |m-n|\le T} b(m)e(cm/q),\quad |g_q|\le1.
$$

在 $I$ 中任意区间上，$\sup |u_{c/q}|+\sum |u_{c/q}(n+1)-u_{c/q}(n)|\ll (1+N/T)N^\eta$，因为窗口平移一步至多更换两个端点。对任意 $v\le L$、$j\bmod v$，$q\le R^2\le Q_0$，由定义有

$$
 \|\alpha+j/v-c/q\|_{\mathbb R/\mathbb Z}>1/(qA)\quad(\alpha\in\Omega).
$$

因此几何级数与分部求和给出点值界 $O(qA(1+N/T)N^\eta)$。Farey 项数至多 $R^4$，求和后得 $O(A R^6(1+N/T)N^\eta)$。乘上真 β 再作 (2) 的展开，最多多出 $4DM$。物理平移 $n\mapsto n+2$ 只改变常相位和求和区间的两个端点。故两种真预筛平滑项 $S$ 都满足

$$
 \sup_{\alpha\in\Omega}|\widehat S(\alpha)|
 \ll_{a,\eta} A N^{10\rho+\rho/100+2\eta}.
$$

这里 $A\ll N^{1/2-1/1000}$。取 $\eta=1/100000$，上式即小于 $N^{1/2-1/2000}$。因此长度 $1/B$ 的任意频格在 $\Omega$ 内的平滑项能量 $\ll N^{1/2-1/1000}$。代入 (3) 的 Fejér 核论证，同样消去全部含平滑因子的深次弧相关。在普通素数分支，深次弧剩下的是预筛 Cramér 粗数项自身的相关。[物理核原定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L27205) · [有限平滑算子](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L27483)

## 换筛后的真实三素因子项

设 $A_1=\lceil N^{1/10}\rceil$，$B_1=\lceil N^{1/3-a}\rceil$。固定 $a>0$ 时最终有 $A_1\le B_1$ 及 $8(B_1-1)^3<N$。在 $I$ 上，上游 `triple_cube_error` 把 `triplePenalty` 写成两个 Dirichlet 卷积之和，加上一个绝对值至多为 1、仅支撑于立方数的误差。两个卷积依次为 `tripleSingleton * largePair` 和 `(highPrime * highSquare)/3`。每个系数的绝对值均不超过 1。第二因子若非零，其下标必定至少为 $B_1^2$。第一因子下标 $m$ 因而满足

$$
 N^{1/10}\le m\le N/B_1^2\le N^{1/3+2a}.
$$

把第一因子分成 $[M,2M)$ 的二进区间，并把不在实际支撑的系数置零。第二因子的范围可取 $[1,\lfloor N/M\rfloor]$，所以两行系数平方和的乘积至多为 $N$。对于任意输出前缀 $C\le N$，`GoldbachBeaumontBilinear.local_bilinear_rational_energy` 适用于该 Dirichlet 卷积。取其物理长度 $h=\lfloor H_0/12\rfloor$、频宽 $\delta=1/H_0$、行长 $M$，满足 $6h\delta\le1$。若从 (2) 得到的某个平移频率的既约分母为 $Q_0<q\le A$，则 Dirichlet 逼近误差 $\le1/(qA)\le1/q^2$。上游 `rationalWindowScale` 给出的双边频格能量上界为

$$
 \frac{4N}{h}\left(1+\frac{2(2\lfloor h/M\rfloor+1)}q\right)
   (2M+4q(1+\log(2q)))
 \ll N\left(\frac{M+q\log(2q)}{h}+\frac1q+\frac{\log(2q)}M\right).
$$

此处 $M\ge N^{1/10}/2$、$M\le N^{1/3+2a}$，$q\gg N^{1/2000}$、$q/h\ll N^{-1/1000}$，故每个箱的能量 $\ll N^{1-1/2000}$。将 $O(\log N)$ 个箱恢复，能量至多另乘 $O(\log^2 N)$。该估计对所有前缀一致，可用前缀相减截取 $I$ 中任意子区间。`triple_density_normalizer` 给出密度倒数在 $I$ 上非负单调且至多 $K_a\log N$。有限 Abel 求和后，在频格 $L^2$ 范数中至多另乘 $2K_a\log N$。立方误差的 Fourier 高度由 `cube_count` 控制为 $O_a(N^{1/3}\log N)$。[双线性频格定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1162e3a64f65d103aa033684895382f9a227d73f/lean/Conjectures/Cuts/Task5f859b375754df9a135c4965.lean#L1174) · [精确两卷积等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L7552) · [归一化的单调性和高度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/492cd471141c44e895cda56b2ba45c88febf563e/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L4316)

实际换筛项是 $1_I(n)\,\texttt{tripleLambda}(N,a,n+2)\beta_t(n)$。先按 (2) 展开 $\beta_t(n)$，这个分支的相位因子为 $e(0)=1$。再令 $m=n+2$，截取 $(I+2)\cap I$，平移只引入一个模为一的常数。余下至多两个端点，`model_edge_height` 和 `global_cramer_bounds` 给出每点 $O_{a,\eta}(N^\eta)$。最后乘回 $(4DM)^2$ 的 β 能量损失，此处的 $M$ 指 (2) 的 `modelNorm`，即可得到 (1) 中同样的 $N^{1-1/250000}$。因此 (3) 对任一含真换筛三素因子项的深次弧交叉相关也成立。两个分支在 $\Omega$ 上均只剩对应的预筛 Cramér 粗数自相关。

## 留给剩余频带的精确输入

对这两个分支各写 $F=\texttt{chenRawCramerDefect}\,1_I$，设 $C_\beta(n)=1_I(n)\operatorname{cramer}(P,\operatorname{modelArgument}(t,n))\beta_{\rm pre}(\operatorname{preArgument}(t,n))$，此处 $P=\lceil N^a\rceil$。写 $V=F+C_\beta$，即有素数或三素因子源减掉物理平滑源。在 $\Omega$ 上，$V$ 的每格能量满足 (1)。$F,C_\beta,V$ 的全局平方和均为 $O(N^{1+1/1000000})$，其中 $F$ 可用 `chen_cramer_defect_subpower`，$C_\beta$ 可用 `cramer_bounds`、`global_cramer_bounds` 和 `beta_sieve_height`。令

$$
 R_{U}(h)=\int_\Omega |\widehat U(t)|^2 e(-ht)\,dt.
$$

展开 $|\widehat F|^2-|\widehat{C_\beta}|^2=|\widehat V|^2-\widehat V\overline{\widehat{C_\beta}}-\widehat{C_\beta}\overline{\widehat V}$。对三项分别用 (3)，共轭的一项换 $h\mapsto-h$，得到

$$
 \sum_{D_0<|h|<B}|R_F(h)-R_{C_\beta}(h)|\ll_a BN^{1-1/1000000}.
$$

这一结论保留了真实的 signed 上下预筛，且 $1/1000000>\rho/10$。因此可把 `ChenGlobalLagBound` 的解析输入进一步缩小为厚弧上的全缺陷贡献，以及深次弧中两个纯粗数模型的贡献。

## 后续分解：平衡半素数

还可用最小素因子把纯粗数问题进一步拆分。下面给出纸笔推导，最小素因子分解、排序完成以及下列指数账已作独立数学复核。Lean 核验范围见末节。

设 $U=N^{2/5}$。对 $n\in I$，$\operatorname{cramer}(P,n)$ 是只依赖 $N,a$ 的 $O(\log N)$ 归一化常数乘以 $1_{P\le n.\mathrm{minFac}}$。当 $N$ 充分大时，这个指标等于以下三个互斥部分之和。

1. $n$ 为素数。$n\in I$ 蕴含 $n\ge P$，故这部分只须把已有素数前缀估计用 Abel 求和去掉 $\log n$ 权。
2. $n=pr$，$p$ 为素数、$P\le p\le U$、$r\ge2$ 且 $p\le r.\mathrm{minFac}$。此时 $p=n.\mathrm{minFac}$，分解惟一。取 $K=2N+1$，将 $1_{[0,N]}$ 在 $\mathbb Z/K\mathbb Z$ 上作完整 Fourier 展开并在 $r.\mathrm{minFac}-p$ 处取值。这正好是所需的序约束，因为两数都在 $[1,N]$。归一化系数对非零频率 $j$ 的模至多为 $1/(2\min(j,K-j))$，其总绝对值为 $O(\log N)$。每个频率分离成模为一的 $p$ 相位和 $r$ 相位。把 $p$ 按二进区间分箱，上一节的双线性界直接适用于这两行，$N^a/2\le M\le N^{2/5}$。因 $a<1/2000$，每个箱的频格能量是 $O(N^{1-a}\log N)$。完成序约束、合并各箱及乘回两个归一化的代价均为固定对数幂，真 β 的额外能量代价为 $N^{2\rho/100}$，故这一部分在 $\Omega$ 上的每格能量为 $O_a(N^{1-a/2})$。
3. $n$ 合成且所有素因子均 $>U$。由于 $U^3>N$，它恰好是两个素数之积，允许两个素数相等。两者均在 $(N^{2/5},N^{3/5}]$，且自动大于 $P$。

第三部分记为 $B_2$。对前两部分应用上述混合相关估计，对次弧节省较小的最小素因子项取搭配因子的全局平方和 $O_a(N^{1+a/4})$，对素数项取 (3) 的高度，得到与单独 $B_2$ 项所成自相关的深次弧差为 $O_a(BN^{1-c_a})$，例如可取 $c_a=\min(a/8,1/1000000)$，仍大于 $\rho/10$。这里的 $B_2$ 保留实际 Cramér 归一化、$n$ 或 $n+2$ 的位移和对应的真 β 权。第三部分的平方根附近双线性箱以及厚弧贡献仍待估计。此分解沿原先固定 $H_0=\lfloor\sqrt N\rfloor$ 的频格。

普通 MRT 长移位定理的高度范围包括 $H=\sqrt N$，但其明示误差为任意固定对数幂；文中也未包括 (2) 的真 β 权。上述局部幂次来自上游有限频格定理。现在仍需估计被去掉的低分母厚弧，以及深次弧上没有预筛素数因子的项，即两个分支各自的预筛 Cramér 粗数自相关。界 (3) 无法单独推出冻结命题。[MRT 原论文定理 1.3、命题 3.4](https://arxiv.org/pdf/1707.01315)

## 验算范围

私有模块 [ChenShortTargetDeepCells.lean](../lean/Conjectures/Goldbach/ChenShortTargetDeepCells.lean) 包含厚弧排除在有理平移下的稳定性 `translate_high`、有限系数频格能量 `combination_energy` 和真预筛四个小除数产生的总质量 `divisor_phase_mass`。这三个引理已经通过 Lean 4.36.0，仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。上游原文件的两个已发布频格定理与本文余下算术代入列在各节，本文的最终相关界及平衡半素数分解尚未连成 Lean 定理。MRSTT 对短区间局部 Fourier 和给出另一条分析路线；本页印出的幂次直接使用上游 Beaumont 固定频格估计。[MRSTT 定理 4.2](https://arxiv.org/html/2411.05770v2#S4.Thmtheorem4.2)
