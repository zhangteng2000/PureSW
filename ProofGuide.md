# 证明说明

## 1. 三个结论及其等价性

打开 [Reflection.lean](SWStart/Reflection.lean) 的末尾，可以看到三个不带数学前提的等价定理。

```lean
theorem main_iff_core : MainStatement.{u} ↔ SeparableCase.{u}
theorem local_iff_core : LocalStatement.{u} ↔ SeparableCase.{u}
theorem main_iff_local : MainStatement.{u} ↔ LocalStatement.{u}
```

[Results.lean](SWStart/Results.lean) 给出三个命题各自的证明。三个目标在 [Basic.lean](SWStart/Basic.lean) 定义。以下先解释从命题 4.2 推出主定理的关键引理，再介绍可分情形的证明。中间保留了探索过程中得到的条件性结果，最终证明使用的无迹分支见第 3.18 至 3.41 节。

## 2. 引理 5.1 的替代证明

原稿通过原子中心投影、支撑投影以及 Jordan 分解来处理纯态分离。当前实现略加强了选取可分子代数时的距离条件。这样可以直接同时延拓两个态，并用酉元在商空间上的右作用证明延拓保持纯性。下面按 Lean 中的依赖顺序说明。

### 2.1 同时逼近两个坐标

在共幺情形，取 $q:A\to A/B$。由 $A/B$ 可分，酉元的右乘作用是商空间上的等距映射，可选择可数族 $D\subseteq\mathcal U(B)$。对任意 $u\in\mathcal U(B)$ 都有一列 $r_n\in D$，使对每个 $x\in A$ 都有

$$
\|q(xr_n-xu)\|\longrightarrow0.
$$

证明先把等距映射限制到一个可数稠密集上，在可数乘积中选择稠密子族，再用等距性推广到所有点。见 [RightAction.lean](SWStart/RightAction.lean)。

先用 [Quotient.lean](SWStart/Quotient.lean) 构造包含 $D$ 和指定种子集的可分共幺闭星子代数 $C_0$，使 $A=B+C_0$。现在在 $A\times A$ 上取最大范数，以 $\Delta B=\{(b,b):b\in B\}$ 为目标子代数，种子为 $\Delta C_0$ 和 $(1,0),(0,1)$。对它们应用 [Hull.lean](SWStart/Hull.lean) 中的可分包构造，得到 $T$。令 $C=\{x:(x,x)\in T\}$。

$C$ 包含 $C_0$，故 $A=B+C$。两个坐标投影元素属于 $T$，故 $C\times C\subseteq T$。于是任给 $x,y\in C$ 及 $\varepsilon>0$，可取同一个 $b\in C\cap B$，使

$$
\max(\|x-b\|,\|y-b\|)
 <\operatorname{dist}((x,y),\Delta B)+\varepsilon.
$$

令 $x=y$ 恢复原稿所需的距离等式。与 $A=B+C$ 合用，得 $C/(C\cap B)\to A/B$ 等距满射。见 [Pairs.lean](SWStart/Pairs.lean) 的 `pair_hull`、`pair_preserves`。

### 2.2 同时延拓

设 $f,g$ 是 $C$ 上在 $C\cap B$ 上一致的态。令

$$
\ell(x,y)=\tfrac12(f(x)+g(y)),\qquad
p(x,y)=\operatorname{dist}((x,-y),\Delta B).
$$

对 $(x,-y)$ 使用上一步的同时逼近。由 $f(b)=g(b)$，可将 $\ell(x,y)$ 改写为 $(f(x-b)+g(y+b))/2$，所以 $|\ell(x,y)|\leq p(x,y)$。Hahn–Banach 给出延拓 $H$，仍满足 $|H|\leq p$。它是压缩映射，且 $H(1,1)=1$，所以为态。设

$$
F(x)=2H(x,0), \qquad G(x)=2H(0,x).
$$

两者都正且保幺，分别延拓 $f,g$。由于 $p(b,-b)=0$，有 $F|_B=G|_B$。这就是 `pair_state_extension`。

### 2.3 不同纯态的均方分离

若 $f\ne g$ 且均为纯态，在 $C\times C$ 上取正泛函 $(x,y)\mapsto f(x)+g(y)$ 的 GNS 表示，沿对角嵌入限制成 $C$ 的表示 $\pi$。记 $v=[(1,0)]$，$w=[(0,1)]$。令 $K=\overline{\pi(C)(v+w)}$。

$K$ 是约化子空间。若 $v$ 在 $K^\perp$ 上的分量 $t$ 非零，则 $w$ 在该空间上的分量为 $-t$。因为两个原向量态都纯，正交分解中这个分量归一化后必须给出原态。$t$ 与 $-t$ 定义相同的向量态，矛盾。故 $v\in K$。

因此任给 $\varepsilon>0$，都可选 $c\in C$ 同时满足

$$
\sqrt{\|f((1-c)^*(1-c))\|}<\varepsilon,\qquad
\sqrt{\|g(c^*c)\|}<\varepsilon.
$$

$c$ 不要求是投影，也不要求有统一范数界。见 [Vectors.lean](SWStart/Vectors.lean) 的 `pure_vector_split`、`vector_in_diagonal_closure`、`pure_selector`。

### 2.4 用右作用恢复纯性

固定 $u\in\mathcal U(B)$ 和第一步的 $r_n$，令 $y_n=u^*(r_n-u)$。由于两态在 $B$ 上一致，

$$
|(F-G)(x)|\le 2\|q(x)\|.
$$

先固定上一步的 $c$，再选择 $n$。对 $x=c^*u^*$ 使用右作用逼近可得 $(F-G)(c^*y_n)\to0$。另一方面，Cauchy–Schwarz 不等式给出

$$
|F(y_n)|\le |(F-G)(c^*y_n)|
 +\left(\sqrt{\|F((1-c)^*(1-c))\|}+
 \sqrt{\|G(c^*c)\|}\right)\|y_n\|.
$$

利用 $\|y_n\|\le2$ 和
$\operatorname{Re} F((r_n-u)^*(r_n-u))\le2|F(y_n)|$，即可使均方误差任意小。代码直接使用每个误差界下的存在性。

若 $F=aM+bN$，其中 $a,b>0$ 且 $a+b=1$，限制到 $C$ 后由 $f$ 的纯性有 $M|_C=F|_C$。态的 Cauchy–Schwarz 不等式与支配关系给出

$$
a|M(r_n-u)|^2\le \operatorname{Re}F((r_n-u)^*(r_n-u)).
$$

又因 $r_n\in C$，令误差趋于零可知 $M(u)=F(u)$。$B$ 由酉元复线性张成，且 $A=B+C$，所以 $M=F$。这证明 $F$ 纯。交换两态可证 $G$ 也纯。由 $B$ 分离纯态得到 $F=G$，与 $f\ne g$ 矛盾。见 [Norming.lean](SWStart/Norming.lean) 与 [Reflection.lean](SWStart/Reflection.lean)。

## 3. 命题 4.2 的证明

### 主要步骤

- [Irreducible.lean](SWStart/Irreducible.lean) 从交换子只有标量推出非零向量循环。由受支配泛函构造交织算子 $T$，利用 $T^*T$ 为标量，证明单位向量态为纯态。
- [Restriction.lean](SWStart/Restriction.lean) 考虑 $\pi(B)'$ 中的酉元 $U$。单位向量 $v$ 和 $Uv$ 给出在 $B$ 上相同的纯态，故在 $A$ 上相同。极化得到 $U^*\pi(a)U=\pi(a)$。再利用交换子由酉元线性张成，得到不可约性限制结论。
- [WeakBall.lean](SWStart/WeakBall.lean) 在矩阵系数的乘积空间中取收缩算子的像的闭包。Tychonoff 紧性给出紧集，Riesz 表示保证每个点仍是一个收缩算子的矩阵系数。
- [Graph.lean](SWStart/Graph.lean) 用向量上的强连续性和弱算子单位球上的系数连续性，证明交换关系的图闭。把不满足严格不等式的闭集沿紧因子投影，得所需开性。
- [MatrixTests.lean](SWStart/MatrixTests.lean) 取单位向量 $e$。对稠密向量对 $x,y$ 和任意正误差，以
  $g_{x,y}(T)=\langle y,Tx\rangle-\langle e,Te\rangle\langle y,x\rangle$
  作为检测泛函。若每个对应的开集都稠密，Baire 定理给出所有这些检测量同时为零的一点。于是其交换子全部为标量。

### 3.1　表示扩张空间

[Envelope.lean](SWStart/Envelope.lean) 选定一个 $A$ 的表示 $\rho$，考虑在 $B$ 上与它一致的全部表示。对每个 $a$，把算子除以 $\|a\|+1$ 后放进弱算子单位球。在球的乘积中取这些表示的闭包，得到紧空间。紧化中的元素恢复为保幺、保持伴随的线性压缩，在 $B$ 上取值固定。

[ExtensionSpace.lean](SWStart/ExtensionSpace.lean) 在该空间中使用缺陷
$$
\operatorname{Re}\langle x,\Phi(a^*a)x\rangle-\|\Phi(a)x\|^2.
$$
它非负。在此量等于零的点，弱算子系数及二阶矩就足以推出相应向量上的强收敛。若对所有 $a,x$ 都为零，乘法关系可以传到该点。对可分 $A,H$，只需在可数稠密集上检验，因此实际表示组成稠密 $G_\delta$ 集。Lean 由此给出 `Xset_baire`。整条证明只需要 Baire 性。

### 3.2　引理 2.1 所需的对角唯一性

[DiagonalUniqueness.lean](SWStart/DiagonalUniqueness.lean) 的 `unique_of_determining` 给出后文实际使用的结论。设 $\pi$ 是固定的表示，$D_n$ 递增，每层含有一个有限正交投影分解 $P_{n,i}$ 并包含在这些投影的线性张成内。它们与 $\pi(A)$ 交换。所需的极大性写在 [DoubleCommutant.lean](SWStart/DoubleCommutant.lean) 的 `Determining` 中。若 $T$ 同时与 $\pi(A)$ 及所有 $D_n$ 交换，而 $Z$ 与所有 $D_n$ 交换，则 $T$ 与 $Z$ 交换。在可分 Hilbert 空间上，[FactorRepresentation.lean](SWStart/FactorRepresentation.lean) 的 `spectral_diagonal` 通过极大交换投影族、可数化和逐次细分证明所需的分解存在。给定这些几何条件和纯态分离，紧化中与各层交换的元素只能是 $\pi$。这条证明不需要预先假定延拓唯一，也没有把论文引述的 Sakai 定理作为公理加入。

1. [Probe.lean](SWStart/Probe.lean) 在每个测试元 $a$ 上考察正元
   $$
   R(a,c,z)=(1-c^*)^*(1-c^*)+
     \big(c(a-z1)\big)^*c(a-z1).
   $$
   若态 $f$ 在每个稠密测试元上都能让 $f(R)$ 任意小，则 $f$ 纯。理由是若 $f$ 有正权重的凸分量 $g$，相同的误差也对 $g$ 趋零。Cauchy–Schwarz 给出 $g(c)\to1$、$g(ca)\to g(a)$，又有 $g(ca)-z g(c)\to0$。所以同一列 $z$ 同时趋于 $f(a)$ 和 $g(a)$。
2. [ProbeCover.lean](SWStart/ProbeCover.lean) 固定一个元素和误差阈值，把在 $B$ 上相同、在该元素上差异至少达到阈值的态对组成紧集。由 [PureRestriction.lean](SWStart/PureRestriction.lean) 的 `pure_vs_state`，每个这样的态对的第一项都不纯。因此每次检验只要有有限个备选 $(c,z)$，就能从上述可数族中抽出有限个检验覆盖所有坏态对。[Weighted.lean](SWStart/Weighted.lean) 把该估计换成未归一化的向量形式，零向量单独处理。
3. [TwoVector.lean](SWStart/TwoVector.lean) 在 $H\oplus H$ 上投影到两向量对角轨道的闭包。投影的四个分量均与原代数交换，由此得到双交换子元素在两个向量上的同时逼近。[MixedApprox.lean](SWStart/MixedApprox.lean) 在实 Hilbert 空间中取正交补，推出对指定 $x,y$ 可同时逼近 $Z^*x$ 和 $Zy$。
4. [StepAlgebra.lean](SWStart/StepAlgebra.lean) 使用分段算子和分段向量。在所有充分细的层，前者在每块上作用如某个 $\pi(c)$，后者为 $x$ 的相应分量的某个标量倍，系数都取自固定有限集。[DoubleCommutant.lean](SWStart/DoubleCommutant.lean) 由极大性证明分段向量闭包的正交投影 $Z$ 属于分段算子代数的双交换子。用分段向量 $y$ 逼近 $Z\pi(a)x$，再用分段算子 $T$ 同时逼近所需的两个向量，得到
   $$
   \|x-T^*x\|^2+\|T(\pi(a)x-y)\|^2\le\delta .
   $$
   这个量在任意足够细的层都恰好是 $P_{n,i}x$ 的各块检验误差之和。见 `piece_energy` 和 `resolution_of_maximal`。
5. [Resolve.lean](SWStart/Resolve.lean) 预先按几何级数分配所有检验的误差。选好有限子覆盖后，在同一细分层实现所有被选中的检验。把每一块的上界相加并令总预算趋于零，得到所有向量二次型相等，最后用复极化恢复算子相等。

### 3.3　对角唯一性以后的步骤

以下部分早期文件保留了假定存在给定等距分解的证明。第 3.5 节说明当前入口如何消除该假设。

- [Lock.lean](SWStart/Lock.lean) 采用递减闭集的紧性，将唯一性转化为有限层的邻域控制。给定邻域，只要另一表示与一个充分细的层交换，它就落在邻域里。
- [Shift.lean](SWStart/Shift.lean)、[Moving.lean](SWStart/Moving.lean) 从交换子中的两个互补等距元 $u,w$ 出发，假设 $(w^n)^*x\to0$。构造坐标 $w^nu$，再移动第一坐标使其强趋于恒等算子。[Amplification.lean](SWStart/Amplification.lean) 在紧化中同时解可数个交织等式，证明可数放大的稠密性。坐标必须两两正交。
- [OrbitDensity.lean](SWStart/OrbitDensity.lean) 用两组分解 $v_i,w_i$ 匹配出酉元 $\sum_i v_iw_i^*$。已给出可数放大上的对角分解时，上述邻域控制推出固定表示的酉轨道稠密。
- [Transfer.lean](SWStart/Transfer.lean) 用酉共轭和唯一性证明，同时与 $\rho(B)$ 和各层对角代数交换的算子也与 $\pi(A)$ 交换。[Transport.lean](SWStart/Transport.lean) 证明酉共轭保留紧化、对角唯一性和等距分解。[Flatness.lean](SWStart/Flatness.lean) 把对某个固定表示的有限层平坦性估计传给整个稠密轨道。
- [Assembly.lean](SWStart/Assembly.lean) 说明给定两两不交的延拓表示与交换子内的等距元后，分块直和的交换子中所有非对角块都是零。于是各范围投影是中心元。该文件也证明同一网在两个表示下分别弱趋于 $I$ 与 $0$ 足以推出不交。
- [Diagonals.lean](SWStart/Diagonals.lean) 和 [Blocks.lean](SWStart/Blocks.lean) 利用紧性选取同时控制邻域和测试误差的有限层，再用中心分块得到开集中的适当表示。此后可用 Baire 定理选到标量交换子，和纯态分离导出的不可约性限制结论矛盾。

### 3.4　真包含下的具体无原子因子

[ExtremePair.lean](SWStart/ExtremePair.lean) 在 $A\times A$ 的态空间中考虑满足 $F(b,-b)=0$ 对所有 $b\in B$ 成立的紧凸集。真包含先给出自伴元和非零距离。用 Hahn–Banach 及极点定理可找到该集合的极点 $F$，对某个 $a$ 有 $F(a,-a)\ne0$。对 $F$ 取循环表示 $\pi$，令 $\sigma(a)=\pi(a,a)$。如果 $\sigma(a)$ 对每个 $a$ 都落在 $\sigma(B)''$，就能同时逼近两个向量上的作用，与反对角系数非零矛盾。详见 [Strict.lean](SWStart/Strict.lean)。

[CommonCenter.lean](SWStart/CommonCenter.lean) 与 [CentralRestriction.lean](SWStart/CentralRestriction.lean) 对 $\sigma(B)''$ 的中心投影作压缩。先用对角唯一性把所需的交换关系传给 $\sigma(A)$，再用极端性、循环性排除非平凡中心投影。[Half.lean](SWStart/Half.lean) 和 [ProjectionCommute.lean](SWStart/ProjectionCommute.lean) 把与全部投影交换提升到与整个代数交换。[FactorReduction.lean](SWStart/FactorReduction.lean) 由此证明中心只有标量。

若 $P=\sigma(B)''$ 中有非零投影 $p$ 满足 $p\sigma(b)p\in\mathbb C p$，那么 $pH$ 的每个单位向量在 $B$ 上诱导纯态。证明把 $p$ 当作双交换子中的算子，使用伴随与原算子的同时逼近来满足纯态检验。延拓唯一性和极化给出 $p\sigma(a)p=p\rho(a)p$，其中 $\rho$ 是任一同限制的延拓。将 $a$ 换为 $bac$，再使用 $p$ 的中心支撑为一，得到 $\rho=\sigma$。然而真包含给出一个不同的酉共轭延拓。见 [AtomicCorner.lean](SWStart/AtomicCorner.lean)、[FullSupport.lean](SWStart/FullSupport.lean) 与 [Diffuse.lean](SWStart/Diffuse.lean) 的 `proper_diffuse_factor`。

这个构造本身只断言 $P$ 为无原子因子。仅凭它没有推出 $\sigma(A)''$ 为因子，也没有把它认作原稿中的整个 $L=A^{**}c$。下文改在具体表示上证明所需结论。

### 3.5　绕开乘积型极大交换代数

[Copies.lean](SWStart/Copies.lean) 在 $\ell^2(\mathbb N,H)$ 上逐坐标实现可数放大。[SlotShift.lean](SWStart/SlotShift.lean) 令 $u$ 把第 $i$ 个坐标送到第 $2i$ 个坐标，$w$ 送到第 $2i+1$ 个坐标。两者的值域正交且和为全空间。$w^{*n}$ 在任意有限支撑向量上最终为零，利用一致范数界得到强收敛。`copies_shift_model` 由此证明所有可数放大都有所需纯移位。

给定有限分解 $P_i$，取值域互补的等距元 $u_n,v_n$，让 $u_n$ 强趋于单位，再取各块都与单位等价的分解 $E_i$。构造

$$
Q_{n,i}=u_n P_i u_n^*+v_n E_i v_n^*.
$$

每个新块至少包含一个等距元的值域。[Absorb.lean](SWStart/Absorb.lean) 证明它与单位等价。由 $Q_{n,i}u_n=u_n P_i$ 和投影的收缩性得到强逼近，包括 $P_i=0$ 的情况。详见 [Dilate.lean](SWStart/Dilate.lean) 和 [Approx.lean](SWStart/Approx.lean)。

[Stable.lean](SWStart/Stable.lean) 与 [StableSets.lean](SWStart/StableSets.lean) 在紧空间上检验交换关系。若原分解不允许坏点与所有投影交换，则新分解最终也不允许。这分别适用于给定开邻域的补集，以及系数测试超过阈值的收缩算子。于是 `orbit_dense_shift` 只用移位和已经证明的对角唯一性就能给出轨道稠密。[ShiftDensity.lean](SWStart/ShiftDensity.lean) 同时满足两个有限条件，再拼接不交延拓并使用 Baire 定理。早期模块中的 `ProductDiagonals` 已从这条推导中消去。

### 3.6　从正交中心投影到不交延拓

设 $C=\sigma(B)$，$C''$ 是因子，$p\in C'$ 是非零投影。[Detection.lean](SWStart/Detection.lean) 先用交换子的因子性和中心支撑消去法证明，对每个非零向量 $x$ 都有 $a\in C'$ 满足 $pax\ne0$。取可数子覆盖，得到一列 $t_i\in C'$，$pt_i=t_i$，它们的核的交为零。

[Stack.lean](SWStart/Stack.lean) 中的正交等距元列将这些算子的可数放大送到互相正交的坐标。用严格正的系数使级数按范数绝对收敛，从而得到一个单射 $T$，它的值域在放大的 $p$ 中，并与放大的 $C$ 交换。[Polar.lean](SWStart/Polar.lean) 取 $S=(T^*T)^{1/2}$，将 $Sx\mapsto Tx$ 由稠密值域延拓为等距元。使用投影吸收，得到值域投影恰为放大的 $p$ 的等距元。该结论见 [CopiesFull.lean](SWStart/CopiesFull.lean)。

[CentralCompression.lean](SWStart/CentralCompression.lean) 对这一等距元 $v$ 定义压缩表示 $a\mapsto v^*\pi(a)v$。中心性使压缩成为同态。任意两个压缩表示间的交织算子都能嵌回 $\pi(A)'$。若对应的投影中心正交，嵌回的算子只能为零。于是 [CentralSupply.lean](SWStart/CentralSupply.lean) 的 `disjoint_of_central` 将中心投影的存在性转化为不交表示族的存在性。整个过程在同一限制的可数放大上完成。

### 3.7　从向量泛函的不可分性构造不交延拓

另一条路线使用所有延拓的向量泛函的集合

$$
\mathcal V_\sigma=\{a\mapsto\langle x,\pi(a)x\rangle : \pi|_B=\sigma|_B,\ x\in H\}\subseteq A^*.
$$

这里没有限制 $x$ 为单位向量。设已选有限个延拓 $\pi_i$，把它们全部矩阵系数的范数闭线性张成记作 $W$。$H$ 可分，矩阵系数对向量按对偶范数连续，所以 $W$ 可分。若 $\mathcal V_\sigma$ 不可分，就能选取 $\rho,x$ 使 $\omega_x\circ\rho\notin W$。

令 $M$ 为从各 $\pi_i$ 到 $\rho$ 的交织算子的值域的闭线性张成。若 $x\in M$，由交织关系可得 $\omega_x\circ\rho\in W$，矛盾。于是 $M^\perp$ 的投影非零，与 $\rho(A)$ 交换，且消去所有来自旧表示的交织算子。[EscapingCorner.lean](SWStart/EscapingCorner.lean) 证明这一点。[EscapingCut.lean](SWStart/EscapingCut.lean) 处理放大与压缩，[Nonseparable.lean](SWStart/Nonseparable.lean) 对有限族归纳，从不可分性得到任意大小的不交族。

如果 $\mathcal V_\sigma$ 可分，[NormPoint.lean](SWStart/NormPoint.lean) 用对偶范数闭球的闭原像、可数稠密向量和 Baire 定理得到所有向量的共同范数连续点。这里得到原稿引理 3.1 的连续点结论，没有使用它关于整个 $L$ 为因子的结论。

### 3.8　共同连续点怎样约束因子表示

[Separator.lean](SWStart/Separator.lean) 与 [DisjointDistance.lean](SWStart/DisjointDistance.lean) 只使用严格正的统一下界。给定不交的表示及两个单位向量，先在二分块直和中取第一块的中心投影 $p$，再将 $4p$ 作两向量混合逼近，得到 $z$。用

$
c=(1+z^*z)^{-1},\qquad \|c\|\le 1,\qquad \|cz^*\|\le 1
$

把无范数约束的逼近变成对偶单位球上的分离。两个向量态的范数距离至少为 $1/4$，这里不需要最优常数 $2$。

[NormOrbit.lean](SWStart/NormOrbit.lean) 在同一放大限制的扩张空间上使用轨道稠密性。若两个无限重数延拓不交，就能从它们的轨道各取一个点，使同一个向量的两个泛函都离连续点处的值小于 $1/8$，与上述下界矛盾。[CutMultiplicity.lean](SWStart/CutMultiplicity.lean) 给出中心压缩后仍有无限重数的证明。

[FactorPoint.lean](SWStart/FactorPoint.lean) 把原空间上的任一延拓存在非平凡中心投影的假设，转成放大空间上两个不交的无限重数延拓。因此只要放大空间有共同连续点，原空间上每个延拓的双交换子都是因子。[TwoSteps.lean](SWStart/TwoSteps.lean) 还证明了任意两个这样的延拓之间有非零交织算子。这些量词针对给定的具体表示空间，未断言双对偶中心支撑整个角上的所有正规表示都已包含在内。

### 3.9　线性收缩映射的唯一性

[Contractive.lean](SWStart/Contractive.lean) 把第 3.2 小节的唯一性推广到任意满足 $\|F\|\le1$ 且 $F(b)=\sigma(b)$ 的线性映射。对非零 $x$ 使用 $a\mapsto\langle x,F(a)x\rangle/\|x\|^2$。由于 $1\in B$，该泛函在单位处为一且为压缩映射，因而是态。对角有限分解上的加权误差估计继续成立。

若 $F(A)\subseteq\sigma(B)''$，则 $F(a)$ 自动与分解中的所有投影交换，故 $F(a)=\sigma(a)$。这与真包含矛盾。这个结果是原稿引理 2.3 所需的具体表示版本。`retract_rigidity` 不负责构造 $F$。

### 3.10　早期的三个条件证明入口

按可分性分支的入口是 [TwoSteps.lean](SWStart/TwoSteps.lean)。它以 $\mathcal V_{\sigma^{(\infty)}}$ 在对偶范数下的可分性为分界。

| 分支 | 早期推导 | 当前状态 |
|---|---|---|
| 范数可分 | `small_fiber_factors` 得到共同连续点、原空间上的因子性和非零交织算子。给定 $F$ 后，`retract_rigidity` 排除真包含 | `RetractionStep` 中的 $F$。若适用原稿 $\mathrm{III}_1$ 反证，也可直接排除相应假设 |
| 范数不可分 | `large_fiber_disjoint` 给出任意有限个不交延拓。得到平坦性之后，`dense_of_shift` 和 `contradiction_of_shift` 完成 Baire 反证 | 见 3.12，已通过另一条路线排除此分支 |

另外保留两个较早的入口。

[CenterFlat.lean](SWStart/CenterFlat.lean) 给出沿用正交中心投影路线的入口。`CenterStep` 要求对每个有限大小 $m$，能在固定的放大限制上找到一个延拓，使其交换子中心含 $m$ 个非零正交投影。允许延拓随 $m$ 变化。

[Dichotomy.lean](SWStart/Dichotomy.lean) 的 `main_of_rigidity_flat` 只要求解决以下两项。

- **平坦性**。给定 `FactorInputs`，在固定放大限制上找到一个延拓 $\rho$，使 $\tau=\rho^{(\infty)}$ 满足 [SmallChain.lean](SWStart/SmallChain.lean) 的 `AbelianFlat`。即对 $\tau(A)'$ 中给定的自伴封闭交换族、一个单位向量 $e$、向量 $x,y$ 和误差 $\epsilon>0$，有一个与 $\tau(A)$ 交换的酉元 $w$，使所有该族中的收缩算子 $T$ 同时满足 $|\langle w^* y,T w^* x\rangle-\langle w^* e,T w^* e\rangle\langle y,x\rangle|<\epsilon$。这还涉及合适表示的选择。
- **刚性**。一旦有了平坦延拓，`norm_branch_of_flat` 推出向量泛函范数可分、存在共同连续点，并且无法实现任意大的中心投影族。条件定理把剩余的刚性要求记为 `RigidityStep`。最终证明从第 3.11 节开始改用对延拓的直接控制。

这些陈述是对具体证明路线的充分条件。其量词适用于任何满足 `FactorInputs` 的表示，强于只对一组特选见证提出要求。若后续证明需要特选的见证，可以直接将它交给 `central_flat_obstruction` 或 `norm_branch_of_flat`。工程中没有把这些充分条件当作已经成立的事实。


### 3.11　有迹向量时消除回缩假设

[AfterTrace.lean](SWStart/AfterTrace.lean) 在可分分支中增加了一个已完成的反证。在给定的可数放大空间上，如果存在单位向量 $x$ 使 $b\mapsto\langle x,\sigma^{(\infty)}(b)x\rangle$ 在整个 $B$ 上是迹态，就不能出现这个真包含。该文件的早期入口使用两个显式前提，下面消去 `LargeFlatStep`。

**延拓纤维**　先在原表示 $\sigma$ 的作用空间上取一个单位向量 $x$。令 $\phi(b)=\langle x,\sigma(b)x\rangle$，并记
$
F_\phi=\{f\in A^*:\|f\|\le1,\ f|_B=\phi\}.
$
因为 $\phi(1)=1$，其中的泛函都是态。每个 $f\in F_\phi$ 有循环表示 $(\tau,K,y)$。下列步骤不要求 $\phi$ 是迹。

1. [MatchVector.lean](SWStart/MatchVector.lean) 由两个向量态在 $B$ 上相等，得到从 $\overline{\sigma(B)x}$ 到 $\overline{\tau(B)y}$ 的等距同构，延拓为正交补上取零的部分等距算子 $w$。它交织两边的 $B$ 作用。
2. [MatchFactor.lean](SWStart/MatchFactor.lean) 证明 $\tau(B)''$ 也是因子。取其中心投影 $p$。之前的对角唯一性说明它与 $\tau(A)$ 交换。若 $w^*pw$ 和 $w^*(1-p)w$ 均非零，则 $\sigma(B)'$ 的因子性给出 $T\in\sigma(B)'$ 使 $w^*(1-p)wTw^*pw\ne0$。这与 $p$ 和 $wTw^*$ 交换矛盾。再利用 $y$ 在 $A$ 上循环，得到 $p=0$ 或 $p=1$。
3. [Between.lean](SWStart/Between.lean) 和 [AmplifyMatch.lean](SWStart/AmplifyMatch.lean) 将 $w^*w$、$ww^*$ 分别放大到与单位等价的投影，得到两边放大限制的酉等价。因而可以把 $\tau^{(\infty)}$ 搬回到 $\sigma^{(\infty)}$ 的空间上。[Matching.lean](SWStart/Matching.lean) 的 `all_vector_extensions` 证明 $F_\phi\subseteq \mathcal V_{\sigma^{(\infty)}}$。这是整个纤维的包含，故假设 `SmallFiber` 确实足以推出所需的范数可分性。

**不动点**　当 $\phi$ 是迹态时，$u\in\mathcal U(B)$ 通过 $f\mapsto f(u^*\,\cdot\,u)$ 作用于 $F_\phi$。[WeakFibre.lean](SWStart/WeakFibre.lean) 验证了纤维的弱星紧性、凸性及作用的等距性。先取极小的非空紧凸不变集 $D$，再在其中取极小的非空紧不变集 $K$。利用 Baire 性找到 $K$ 上的范数连续点。由极小性和紧性，$K$ 可被有限个任意小的范数球覆盖。见 [MinimalSet.lean](SWStart/MinimalSet.lean)。

若 $K$ 的范数直径 $d>0$，利用半径 $d/2$ 的有限覆盖，在 $D$ 中反复取中点，可得一个点到 $K$ 中每一点的距离都不超过某个 $r<d$。在 $D$ 内同时满足这些不等式的点构成非空弱星紧凸不变集，由极小性等于 $D$。这会推出 $d\le r$。[Radius.lean](SWStart/Radius.lean) 和 [WeakFixed.lean](SWStart/WeakFixed.lean) 给出这个证明，省去了 Haar 平均。[TraceCentral.lean](SWStart/TraceCentral.lean) 因而得到一个延拓态 $f$ 满足 $f(ba)=f(ab)$，其中 $b\in B,\ a\in A$。

**压缩与回缩**　对上面得到的 $f$ 取循环表示 $(\tau,K,y)$，令 $q$ 为 $\overline{\tau(B)y}$ 上的正交投影。若 $T=T^*$ 与 $\tau(B)$ 以及 $q$ 交换，则 $Ty$ 属于该闭子空间。由中心化等式得
$
\|\tau(b^*)y-Ty\|=\|\tau(b)y-Ty\|.
$
将 $Ty$ 用 $\tau(b_n)y$ 逼近，便能同时控制伴随。代入中心化等式并取极限，得到 $\langle Ty,\tau(a)y\rangle=\langle y,\tau(a)Ty\rangle$。用 $b^*ac$ 代替 $a$，再由稠密性和投影逼近得到 $q\tau(a)q$ 与所有同时交换 $\tau(B)$、$q$ 的算子交换。见 [TraceAction.lean](SWStart/TraceAction.lean)。

在放大空间上，取与 $\tau^{(\infty)}(B)$ 交换的等距算子 $v$，满足 $vv^*=q^{(\infty)}$。由矩阵元逐项检验可得
$
F(a)=v^*\tau^{(\infty)}(a)v\in\tau^{(\infty)}(B)'',\qquad \|F\|\le1,\qquad F(b)=\tau^{(\infty)}(b).
$
[CornerLift.lean](SWStart/CornerLift.lean) 验证了这一步。[TraceBranch.lean](SWStart/TraceBranch.lean) 将 $\sigma$ 的真包含沿放大和酉等价传到此空间上的另一延拓，再用 `retract_rigidity` 排除。最后 [AfterTrace.lean](SWStart/AfterTrace.lean) 的 `small_copies` 证明再次放大仍保留 `SmallFiber`，故迹向量只需在可数放大空间上存在。

### 3.12　排除范数不可分分支

[TwoSteps.lean](SWStart/TwoSteps.lean) 定义的 `LargeFlatStep` 是一个蕴含式。已有 `large_fiber_disjoint` 可以从 `FactorInputs` 和 `¬ SmallFiber` 推出再次放大后的不交延拓族。下面说明为何这个族导致矛盾。因此可以证明这个蕴含式，而不需要在一般因子中证明 `AbelianFlat`。

**选取测试向量。** 在这次放大后的表示 $\tau$ 上记 $R=\tau(B)'$，$P=R'$。由无原子性，在 $P$ 中选取非平凡投影 $p$，令 $Z=2p-1$。考虑

$$
\mathcal N=\{x:\langle Zx,x\rangle=0\},\qquad g_x(T)=\langle Zx,Tx\rangle.
$$

若 $T\in R$，则 $T$ 保持 $pH$ 与 $(1-p)H$。对两边任意等范数向量 $u,v$，有 $u+v\in\mathcal N$。若所有这样的 $g_{u+v}(T)$ 都为零，比较两侧二次型并极化便可知 $T$ 为标量。这是 [Sign.lean](SWStart/Sign.lean) 中的 `sign_scalar`。

**固定一个开邻域。** 用已有的有限分解与强逼近，得到 $R$ 中一族等距算子 $v_i$，其像投影 $e_i=v_iv_i^*$ 两两正交且和为一。任何将这些投影作为约化投影的延拓都在所给邻域中。记 $D=R\cap\{e_i\}'$。在 [Adapted.lean](SWStart/Adapted.lean) 中，集合 $G$ 中的每个 $y$ 都有一个这样的延拓 $\pi$，还有一族两两交换的约化投影 $F$，使 $g_y$ 在 $R\cap F'$ 上为零。$F$ 与 $\pi$ 均可随 $y$ 变动。

$G$ 对复数乘法封闭，而且若 $s,t\in D$ 是像互补正交的等距算子，$y,z\in G$，则 $sy+tz\in G$。在 [Exchange.lean](SWStart/Exchange.lean) 中，取满足

$$
a^*Za+b^*Zb=0,\qquad a^*Zb+b^*Za=0
$$

的 $a,b\in P$。利用两个嵌入 $sv_i,tv_j$ 之差的像投影，证明 $sv_i ax+tv_j bx\in G$。交换条件使相应的两个对角矩阵元相等、两个非对角矩阵元也相等，故以上两个恒等式恰能消去全部项。

**二次型的共同上界。** 若自伴算子 $Y\in D'$ 的二次型在 $G$ 上非正，各压缩 $Y_i=v_i^*Yv_i\in P$ 就满足 [PairBound.lean](SWStart/PairBound.lean) 的成对估计 `PairBound`。`pair_domination` 证明存在同一个 $\ell\in\mathbb R$ 使所有 $Y_i\le\ell Z$。其反证假设每个 $\ell$ 都有某个 $Y_i-\ell Z$ 有正方向。先在正谱上切出投影 $r$，再按 $rZr$ 的正负细分。如果 $rZr=0$，取 $(a,b)=(r,0)$ 就与成对估计矛盾。其余两种情形给出覆盖实轴的两个非空开集。它们必有交点。在交点处，对正负两个角归一化，用因子中非零角间的连接元与正平方根构造上面的一对 $a,b$，得到严格正的二次型和，再次与成对估计矛盾。[PositiveSlice.lean](SWStart/PositiveSlice.lean) 和 [BlockBound.lean](SWStart/BlockBound.lean) 负责谱切分与压缩。由此 $Y$ 在 $\mathcal N$ 上也非正。

**分离与稠密性。** 若 $x\notin\overline G$，定义
$g(v,y)=2\operatorname{Re}\langle v,y\rangle-\|y\|^2$。
[GraphSplit.lean](SWStart/GraphSplit.lean) 用弱紧性得到 $b$ 和 $c$，满足 $\|b\|^2\le c=\operatorname{Re}\langle x,b\rangle<\|x\|^2$，且 $g(x,y)\le c$ 对 $y\in G$ 成立。以 $rT$ 的图子空间所给的投影构造一对新的等距算子，利用第一个等距算子强趋于单位，再令 $r\to0$，得到

$$
g(Tx,y)\le \operatorname{Re}\langle Tx,Tb\rangle\le\|T((x+b)/2)\|^2
\quad (T\in D,\ y\in G).
$$

取 $y=0$ 可知 $T((x+b)/2)\mapsto Tx$ 有界，范数至多为二。延拓并在正交补上取零，得到 $w\in D'$。[AdaptedApprox.lean](SWStart/AdaptedApprox.lean) 中的 `separate_join` 由此构造 $Y=ww^*-1$，它在 $G$ 上的二次型非正，在 $x$ 上严格为正。结合共同上界，得到 $\mathcal N\subseteq\overline G$。

**回到延拓空间。** [LargeBranch.lean](SWStart/LargeBranch.lean) 中的 `dense_balanced` 先用 $G$ 逼近平衡向量，再把相应的投影族扩充为极大族。选择可数分解，利用递减紧集、邻域控制和不交延拓族，得到 $g_x$ 在延拓交换子单位球上一致小的稠密性。`sign_point` 用 Baire 定理得到交换子仅含标量的延拓。`irreducible_restriction` 要求其限制的交换子也只含标量，与放大的重数矛盾。于是 `exclude_supply` 排除不交延拓族，`forced_small` 证明 `FactorInputs` 蕴含 `SmallFiber`。这一条证明没有调用 `NoTraceStep`。

### 3.13　从全局迹推广到一个角上的迹

令 $\tau=\sigma^{(\infty)}$，$P=\tau(B)''$，$R=\tau(B)'$。固定单位向量 $x$，令 $q$ 为 $\overline{\tau(B)x}$ 上的正交投影。`RightTrace` 要求对任意 $T\in qRq$ 和 $S\in R$ 有
$\langle x,TSx\rangle=\langle x,STx\rangle$。
Lean 用 $T$ 和 $T^*$ 的值域均包含在循环子空间中表达角条件。

[Obstruction.lean](SWStart/Obstruction.lean) 中的 `TracialCorner` 只需存在一个投影 $p\in P$，使 $px=x$，且 $x$ 在 $pPp$ 上给出迹。这里允许 $p\ne1$。`right_of_left` 用 $pPp$ 中的算子逼近 $Tx$，利用迹等式同时控制伴随，再取极限得到 `RightTrace`。

对给定的限制向量态，所有态延拓组成弱星紧凸集，其范数可分性由 `all_vector_extensions` 和 `forced_small` 保证。[FibreCentre.lean](SWStart/FibreCentre.lean) 对此集上的连续非扩张对合构造一个共同不动点。若两个循环子空间内的向量给出相同的限制态，[RightTrace.lean](SWStart/RightTrace.lean) 用右侧迹条件得到来自 $B$ 的收缩元逼近所需的向量变换。用 $f\mapsto f(b_n^*\,\cdot\, b_n)$ 的极限在态延拓集上实现反射。

[RightBranch.lean](SWStart/RightBranch.lean) 在该不动点的循环表示中，用反射证明压缩后的算子与相应角中的全部算子交换。放大并搬运回原空间，便能使用 `no_proper_via_copies`。由此 `exclude_trace_corner` 在 `FactorInputs` 下排除了任何这样的向量迹角。该结果没有自动给出抽象半有限因子在指定放大表示中的向量实现。

### 3.14　共同连续点的两个定量结论

**一个同时适用的向量。** 设 $\pi$ 是放大限制的一个延拓，所对应的点对所有向量泛函都是范数连续点。对每个单位向量 $x$ 和 $\varepsilon>0$，[Control.lean](SWStart/Control.lean) 的 `controlled_vector` 给出单位向量 $y$ 和 $\delta>0$，使得对所有延拓 $\rho$ 和所有 $a\in A$ 同时成立

$$
\|a\|\le1,\quad \|\pi(a)x\|<\delta
\quad\Longrightarrow\quad \|\rho(a)y\|^2<\varepsilon.
$$

证明先把一个向量泛函在对偶范数下近似为有限和，各项使用的延拓可以独立选择。再将一组反例 $a_i$ 合成为 $1-(1+\sum_i a_i^*a_i)^{-1}$ 这一个正收缩元。这个合并步骤使 $y$ 和 $\delta$ 都能在选择 $\rho,a$ 之前固定。

**支撑正交时的精确范数。** 设 $\pi_i,\rho_i$ 在 $B$ 上均与 $\tau$ 一致。若 $x_i$ 满足 `SeparatedSupports`，即对每个 $i$，存在 $p_i\in P$ 为投影，固定 $x_i$ 而消去其余 $x_j$，则对 $f_i(a)=\langle x_i,\pi_i(a)x_i\rangle-\langle x_i,\rho_i(a)x_i\rangle$ 有

$$
\left\|\sum_i f_i\right\|=\sum_i\|f_i\|.
$$

[OrthogonalWidth.lean](SWStart/OrthogonalWidth.lean) 直接在 $A$ 上证明该式。`approach_projection` 通过可数放大，在给定有限组向量上同时逼近 $p_i$，所用元素形如 $d=(1+c)/2$，$c\in B$ 为收缩元。`combine_contractions` 证明若 $a,b$ 都在单位球内，则

$$
d^*ad+(1-d)^*b(1-d)
$$

仍在单位球内。`separate_tests` 反复用这个式子将各块各自的试验元合并，在每步传递上界。最后 `real_test` 利用复数相位逼近对偶范数，得到 `orthogonal_norm`。`partition_distance` 给出了原稿第 3 节所需的直和表示版本。

### 3.15　中心化分解下的刚性及其适用范围

[Centralizing.lean](SWStart/Centralizing.lean) 中的 `CentralizingDiagonal` 要求延拓 $\pi$ 有一列决定延拓的递增有限分解，而且各层投影 $e_i$ 同时满足
$\langle x,e_i T x\rangle=\langle x,T e_i x\rangle$ 对所有 $T\in R$ 成立，$x$ 为同一个单位向量。由 `spectral_diagonal` 已有决定延拓的分解。第 3.18 至 3.27 节给出建立中心化条件的路线。

若 $e_i=v_iv_i^*$，$v_i\in R$ 是像互补的等距算子，取 $x_i=v_i^*x$。中心化条件推出 $\langle T x_i,x_j\rangle=0$ 对 $T\in R$、$i\ne j$ 成立。于是投到 $\overline{R x_i}$ 的正交投影属于 $P$ 并满足所需支撑条件。对原先没有给出等距算子的分解，`approx_ranges` 同时逼近有限分解和单位算子，`transport_centralizer` 保证用同一等距算子搬运向量后仍有中心化条件。

由 `lock_centralizer`，在范数连续点附近，所有按此分解拼合的延拓向量泛函都在同一个小球中。若每个单位向量上都能找到相距至少 $\delta>0$ 的两个延拓向量泛函，就对各分量归一化后分别选择这一对延拓。由上一节的等式和 $\sum_i\|x_i\|^2=1$，拼合后的距离至少为 $\delta$，矛盾。所以 `narrow_vectors` 得到

$$
\forall\delta>0\ \exists y,\quad \|y\|=1,\quad
\forall\pi_1,\pi_2\text{ 延拓 }\tau|_B,\quad
\|\omega_y\circ\pi_1-\omega_y\circ\pi_2\|<\delta .
$$

[Reach.lean](SWStart/Reach.lean) 中的 `UniformReach` 要求对给定目标 $x$ 与误差 $\epsilon>0$，有 $M>0$ 使得对每个单位向量 $y$，都可选 $U\in\mathcal U(R)$ 与 $b\in B$，满足 $\|b\|\le M$ 以及 $\|\tau(b)Uy-x\|<\epsilon$。`move_test` 证明这样变换后，向量泛函间距离的上界至多乘以 $M^2$。先定 $x,\epsilon,M$ 再选足够小的 $\delta$，`reach_rigidity` 便得到所有延拓相等。这与 `changed_by_unitary` 相冲突。`reach_of_products` 还证明 $\mathcal U(P)\mathcal U(R)$ 在单位球面上各轨道稠密足以给出 `UniformReach`。

因此，在原稿处理 $\mathrm{III}_1$ 的路线中，有限正交块上的范数等式及连续性反证已经有具体表示版本。若使用这条路线，还需要从实际假设构造连续点处的中心化分解，以及证明适用的一致逼近条件或纤维宽度下界。3.18 节以后的新证明不需要这个下界。其他无迹情形采用第 3.18 节起的回缩构造。当前工程没有假定这些存在性结果。`obstruction_conditions` 列出了反例必须满足的条件，`no_trace_iff_main` 给出等价式。两条定理都不能单独推出主定理。

### 3.16　从态的齐性到向量的逼近

[StateDistance.lean](SWStart/StateDistance.lean) 和 [Homogeneity.lean](SWStart/Homogeneity.lean) 将上一节的两个条件分别归约到投影族与向量态的问题。

对第一项，`CentralizingFamily` 只要求存在一个由 $\pi$ 的约化投影构成的极大两两交换族 $F$，并有同一个单位向量 $x$ 使这些投影满足中心化等式。`diagonal_of_family` 取出可数子族，构造有限分解。各分解的投影都与 $\pi(A)$ 和 $F$ 交换，由极大性，它们仍在 $F$ 中。于是所有层都保留关于 $x$ 的中心化等式。单纯用 Zorn 引理得到的极大族未必保留这条性质。

对第二项，`HomogeneousStates` 只要求对 $P=\tau(B)''$ 上由单位向量 $x,y$ 实现的态及任意误差 $\epsilon>0$，可选酉元 $V\in P$ 使

$$
|\langle x,ax\rangle-\langle Vy,aVy\rangle|\le\epsilon\|a\|\qquad(a\in P).
$$

证明中用到了 3.12 节的分离论证的定量形式。对满足 `JoinClosed` 的集合 $G$，若 $x$ 到 $G$ 的距离至少为 $d>0$，则 `quantitative_join` 给出 $T\in D'$，满足

$$
\|T\|\le2,\qquad \|Tz\|^2\le\|z\|^2\quad(z\in G),\qquad
\|Tx\|^2\ge\|x\|^2+3d^2/4.
$$

具体取 $D=R$，$G=\{c U V y: c\ge0,\ U\in R,\ U^*U=1\}$。在 $a=T^*T$ 上检验上述态不等式，取 $\epsilon=d^2/8$，便排除了距离下界 $d$。归一化后，`iso_from_states` 得到等距算子 $U\in R$，使 $\|UVy-x\|<2d$。`finish_column` 和 `near_iso` 用可数放大中的移位把等距算子强逼近为 $R$ 中的酉元。由 $P$ 与 $R$ 交换，得到 `products_of_states`，继而应用 3.15 节。

`no_centralizing_family` 排除了在态近似齐性下，同一个向量既使延拓向量泛函在该点范数连续，又中心化该点一个极大约化投影族的可能性。`retraction_of_homogeneity` 将该结果用于共同连续点，在上述两项存在性输入下推出 `HasRetraction`。这一论证显式使用态近似齐性。后文另给出无需态近似齐性的证明。

### 3.17　由一个等距算子与中心化投影构造回缩

这是一条独立的充分条件。设 $\tau=\sigma^{(\infty)}$，$R=\tau(B)'$。假定有一个对 $\tau(B)$ 循环的单位向量 $x$，以及 $R$ 中一族投影 $S$，每个 $p\in S$ 都中心化 $x$ 在 $R$ 上给出的向量态。假定另有 $w\in R$ 满足

$$
w^*w=1,\quad ww^*\in S,\quad w S w^*\subseteq S.
$$

还要求与 $S,w,w^*$ 都交换的算子与整个 $R$ 交换。这个要求由 [ShiftMean.lean](SWStart/ShiftMean.lean) 中的 `ShiftGeneration` 精确表达。连同循环性和中心化，这些条件组成 [CyclicShift.lean](SWStart/CyclicShift.lean) 中的 `CyclicShift`。不要求 $S$ 的各投影彼此交换。

**构造初始映射。** 限制态 $\phi=\omega_x\circ\tau|_B$ 的延拓集在对偶范数下可分。取 3.13 节的共同不动点 $f$，在一次放大上把它实现为向量态，由 `match_inner` 和 $x$ 的循环性得到等距交织算子 $v$。压缩给出

$$
F(a)=v^*\pi(a)v,\qquad \|F(a)\|\le\|a\|,\quad F(b)=\tau(b)\quad (b\in B).
$$

对 $p\in S$，反射 $U=1-2p$ 保持 $R$ 上的向量态。利用 $R$ 上向量态的匹配和 `approach_unit`，可用来自 $B$ 的一列收缩元在 $x$ 处逼近 $U$ 的作用。`invariant_compression` 证明 $vx$ 和 $vUx$ 给出同一个延拓态。`cyclic_commute` 对 $b^*ac$ 应用这个等式，再用循环性得到 $F(a)$ 与 $U$ 交换，因而也与 $p$ 交换。

**消去剩余生成元。** 定义

$$
G_k(a)=(w^k)^* F(a) w^k,\qquad
L_n(a)=\frac{1}{n+1}\sum_{k=0}^n G_k(a).
$$

由于 $w S w^*\subseteq S$，每项仍与 $S$ 交换。又由于 $w\in R$，每项都延拓 $\tau|_B$。`weak_limit_maps` 在弱算子球的乘积上固定一个包含自然数余有限滤子的超滤子，对所有坐标取同一超滤子下的极限，得到线性收缩映射 $L$。由

$$
w^*L_n(a)w-L_n(a)=\frac{G_{n+1}(a)-G_0(a)}{n+1}
$$

得到 $w^*L(a)w=L(a)$，再用 $L(a)$ 与 $ww^*$ 交换可得它与 $w,w^*$ 都交换。生成条件就给出 $L(a)\in\tau(B)''$。这在 `shifted_mean` 及 `retract_from_shift` 中得到验证。最后 `exclude_cyclic_shift` 用已有刚性定理排除这一类反例。

**证明边界。** `remaining_obstruction` 将有迹角、循环生成条件、态齐性和共同中心化投影族这几条结论汇合。它描述了一个反例必须避开的情形。最终证明没有要求所有无迹表示都满足这些附加条件。原稿中的一般半有限交叉积不能直接视作这里的 `CyclicShift`，后者还要求具体循环向量和生成元。工程没有将这些结构性输入登记为公理。

### 3.18　由反射平均得到向量泛函的唯一性

以下各节是另一条证明路线。令 $\tau=\sigma^{(\infty)}$，$R=\tau(B)'$，$X$ 为固定 $\tau|_B$ 的延拓表示空间。给定单位向量 $x$，记 $f_\rho(a)=\langle x,\rho(a)x\rangle$。在这一节中假设 $\pi\in X$ 是 $\rho\mapsto f_\rho$ 的范数连续点，且有一列决定 $\pi$ 的递增投影分解，每层的投影都中心化 $x$ 在 $R$ 上的向量态。

**保持距离下界。** 对任一分解中的投影 $p$ 取 $U=1-2p$。$U$ 在 $R$ 中，且 $Ux$ 与 $x$ 在 $R$ 上给出同一向量态。因此可取 $b_j\in B$，$\|b_j\|\le1$，使 $\tau(b_j)x\to Ux$。交换关系给出 $\tau(b_j)Ux\to x$。对 $a\mapsto b_j^*ab_j$ 应用对偶范数收缩性并取极限，得到

$$
\|f_\rho-f_\pi\|\le \|f_{U\rho U^*}-f_\pi\|.
$$

故若存在一个延拓与 $\pi$ 的向量泛函距离为 $r>0$，则距离至少为 $r$ 的延拓集合 $Y$ 非空，且在以上各个反射下不变。这是 [ReflectionMeans.lean](SWStart/ReflectionMeans.lean) 中的 `reflection_distance` 在反射与 $\pi$ 交换时的应用。

**有限次平均和取极限。** `Blends Y` 从 $Y$ 中的表示出发，允许有限次取两个映射的中点。在第 $n$ 层依次将 $F$ 换成 $(F+UFU^*)/2$。这保留与前面投影的交换关系，并使映射与当前投影交换。由此得到 $G_n$。逐点弱算子极限是线性收缩映射，保持 $\tau|_B$，与每层都交换，故由 `contract_diagonal` 等于 $\pi$。

**从平均返回表示。** [ReflectionClosure.lean](SWStart/ReflectionClosure.lean) 使用关于 $F$ 的实仿射函数

$$
L(F;a,v)=\|\pi(a)v\|^2-2\operatorname{Re}\langle\pi(a)v,F(a)v\rangle
 + \operatorname{Re}\langle v,F(a^*a)v\rangle .
$$

当 $F=\rho$ 是表示时，它等于 $\|\pi(a)v-\rho(a)v\|^2$。对每个有限测试集先把 $L$ 求和，再逐层选择和较小的端点，就能在 $Y$ 中找到一个表示，其总误差不超过平均的总误差。极限处总误差为零。以有限测试集与精度为指标，得到 $\pi\in\overline Y$，与范数连续性矛盾。`centralizing_diagonal_unique` 因此推出所有 $f_\rho$ 都相同。

**排除常值。** 若所有 $f_\rho$ 相同，便可以比较 $\tau$ 与任意 $R$ 中的反射对它的共轭。取 $q$ 为 $\overline{\tau(B)x}$ 上的投影，先考虑与 $q$ 交换的反射。对 $b^*ac$ 取矩阵系数，得到压缩到该角的像落在相应双交换子中。应用 `corner_retract` 和 `no_proper_via_copies` 排除真包含。这给出 `varying_extensions`，进而得到 `exclude_centralizing_family`。本节没有使用 `HomogeneousStates` 或 `UniformReach`。

### 3.19　从一个共同连续点传到全部延拓

[ColumnTransfer.lean](SWStart/ColumnTransfer.lean) 和 [AllPoints.lean](SWStart/AllPoints.lean) 处理任意两个延拓之间的交织。设 $\pi$ 为共同连续点，$\rho$ 为另一个延拓，且 $\rho(a)T=T\pi(a)$。先将 $T$ 缩放为收缩元，令 $S=(1-T^*T)^{1/2}$。在 $R$ 中选一对具有互补值域的等距算子 $s,t$，则 $V=sT+tS$ 是等距算子。

用 $R$ 中的酉元 $u_n$ 强逼近 $V$。令 $W(r)$ 是以 $s,t$ 为两列的 $r$ 和 $\pi$ 的直和。当 $n\to\infty$ 且 $r\to\rho$，有

$$
u_n^* W(r)(a)u_n\longrightarrow \pi(a)
$$

逐点强收敛。证明对这两个指标使用乘积滤子。共同连续性以及向量扰动估计给出 $\omega_{Vx}\circ W(r)$ 的范数收敛。由于它等于 $\omega_{Tx}\circ r+\omega_{Sx}\circ\pi$，减去第二项得到 $Tx$ 处所需的连续性。

对向量和交织算子分别极化，可处理来自任意两个交织算子值域的混合矩阵系数。全部交织算子值域的闭线性张成空间的正交投影是中心投影。非零交织与因子性迫使这个投影为一。`dense_links` 和一致向量估计遂给出 `every_extension_continuous`。其中放大后所需的因子性及非零交织来自再次放大与 `small_copies`。只要有 `FactorInputs`，每个延拓都具备上述连续性。

由此，原稿第 3 节中把带期望的极大交换子代数搬到特殊连续点的投影比较步骤，在本路线中可以省去。

### 3.20　从限制表示的投影族构造延拓

[RestrictionExtension.lean](SWStart/RestrictionExtension.lean) 的 `extension_on_levels` 直接从限制表示 $\tau|_B$ 的递增有限投影分解出发。假设有移位模型，且分解满足 `Determining`。对每层，用 `approx_full` 逼近投影，再把延拓拼合。如果紧化中与这一层交换的闭集为空，`stable_neighborhood` 对空开集的结论将与拼合得到的延拓矛盾。各层的非空闭集递减，故有公共点 $p$。记它给出的映射为 $F$。

**乘法性。** 此时 $F$ 仍只是紧化中的点，需要证明

$$
s(a,x)=\operatorname{Re}\langle x,F(a^*a)x\rangle-\|F(a)x\|^2=0.
$$

若态 $f$ 在 $B$ 上的限制为纯态，唯一延拓性质和不可约限制表明，对每个 $a$ 和 $\varepsilon>0$，有 $b\in B$ 使 $f((a-b)^*(a-b))<\varepsilon$。`approximation_cover` 对无法这样逼近的态使用紧性和纯性判据，抽出有限个测试。

对一般的 $x$，`slack_estimate` 给出 $s(a,x)\le\operatorname{Re}\langle x,F((a-b)^*(a-b))x\rangle$。`weighted_slack` 由上述有限测试控制这个缺陷。缺陷在每层正交分解上具有可加性。利用限制表示上的 `resolution_of_maximal`，把有限个测试的误差同时压到任意小，得到 `resolved_slack`。由 `mem_Xset_iff`，$p$ 对应实际的星表示。

因此，只要在 $R$ 中给出一族两两交换的投影，对这一性质极大，且每个投影都中心化同一个向量态，就能先构造与之相容的延拓，再使用 3.18 和 3.19 节反证。这是 `exclude_restriction_family`。它不需要预设任何延拓的交换子含有特定的投影族。

### 3.21　归约到有分离向量的具体因子

对限制表示的单位向量态做 GNS 构造，记得到的循环表示为 $\theta$。其交换子 $M$ 仍为因子，并且循环向量是 $M$ 的分离向量。向量态匹配给出余等距交织算子 $w$，满足 $ww^*=1$。这些结论分别用于 [SeparatingFactor.lean](SWStart/SeparatingFactor.lean) 中的 `diagonal_from_cyclic_factor` 及 [CornerMASA.lean](SWStart/CornerMASA.lean) 中的 `pull_masa`。

假设 $M$ 有极大交换星子代数 $D$ 和单位向量 $y$，使 $\langle y,dTy\rangle=\langle y,Tdy\rangle$ 对 $d\in D$、$T\in M$ 成立。取 $D$ 中每个投影 $e$ 的拉回 $w^*ew$，再扩充为限制表示的极大交换投影族。对于新族中的投影 $p$，它与 $w^*w$ 交换，且 $wpw^*$ 与 $D$ 中所有投影交换。`masa_projection_test` 利用谱投影推出 $wpw^*\in D$。`corner_center` 便给出 $w^*y$ 对整个扩充族的中心化性质。这样可以应用上一节。

### 3.22　把正规态实现为单个向量态

[VectorRealization.lean](SWStart/VectorRealization.lean) 的 `realize_amplified` 具有独立的算子论内容。设 $R=C'$ 在 $H$ 上有分离单位向量 $v$，$y\in H^{(\infty)}$。则存在 $u\in H$，$\|u\|=\|y\|$，使

$$
\langle u,a u\rangle=\langle y,a^{(\infty)}y\rangle\qquad(a\in R).
$$

令 $z$ 为 $v$ 在第零个坐标的嵌入。在 $R^{(\infty)}$ 的交换子单位球中最大化 $\operatorname{Re}\langle Ty,z\rangle$。弱算子紧性给出极大元。左乘第零坐标投影仍保持极大值，可以令 $Ty$ 只在第零坐标非零。

取 $S=(1-T^*T)^{1/2}$。若 $Sy\ne0$，由分离性得到 $C''v$ 的稠密性，再选取坐标和交换子中的收缩元 $U$，使 $d=\operatorname{Re}\langle USy,z\rangle>0$。对每个 $t>0$，

$$
\frac{T+tUS}{1+t^2}
$$

仍是交换子中的收缩元。极大性给出 $d\le t\operatorname{Re}\langle Ty,z\rangle$，矛盾。故 $T^*Ty=y$，把 $Ty$ 的第零坐标取为 $u$ 即可。这里使用的是可数直和上的任意向量，无须把它限定为有限和。

### 3.23　正规态与极大交换子代数

[NormalDiagonal.lean](SWStart/NormalDiagonal.lean) 以 $R=C'$ 表示具体因子。对具有分离单位向量、作用于可分 Hilbert 空间的这种 $R$，`NormalDiagonalStep` 要求存在极大交换星子代数 $D\subset R$ 及单位向量 $y\in H^{(\infty)}$，使

$$
\langle y,(dT)^{(\infty)}y\rangle=\langle y,(Td)^{(\infty)}y\rangle
\quad(d\in D,\ T\in R).
$$

此处用可数直和上的向量表达正规态。若有取值在 $D$ 的双模映射 $E$，并且复合态 $\omega_x\circ E$ 有这样的正规态实现，则 $E(dT)=dE(T)=E(T)d=E(Td)$。`diagonal_of_expectation` 证明这足以得到所需等式。该引理仅对输入的映射使用所列性质，未证明 $E$ 存在，也没有把这些性质定义成一般条件期望的充要条件。

```lean
theorem no_trace_of_normal (h : NormalDiagonalStep.{u}) : NoTraceStep.{u}
theorem core_of_normal (h : NormalDiagonalStep.{u}) : SeparableCase.{u}
theorem main_of_normal (h : NormalDiagonalStep.{u}) : MainStatement.{u}
```

三条蕴含式均已证明。它们给出了一个充分条件。工程没有证明 `NormalDiagonalStep`，也没有证明它与主定理等价。原稿 1708–1727 行在 $\mathrm{III}_1$ 分支中引用 [Houdayer–Marrakchi 的双中心化子工作](https://arxiv.org/abs/2609.11462v2) 以及 Haagerup 和 Popa 的定理来取得带期望的极大交换子代数。工程只在这里说明原稿的思路。对于完成主定理所需的具体表示，下面从有限投影族和酉算子对给出另一个证明。

### 3.24　从有限组投影到极大交换子代数

在 [LocalCuts.lean](SWStart/LocalCuts.lean) 里，记 $R=C'$，$\phi_x(T)=\langle x,Tx\rangle$。用 $p$ 中心化 $\phi_x$ 表示 $\phi_x(pa)=\phi_x(ap)$ 对 $a\in R$ 成立。一个阶段包含单位向量 $x$、有限的两两交换投影族 $F$、正半径 $r$，并且每个 $p\in F$ 都中心化 $\phi_x$。细化时只增加投影，新球包含于旧球。

对稠密向量列中的每个 $y$ 和每个精度 $s=1/(k+1)$，考察是否有 $T\in R$ 满足 $\|T\|\le1$、与 $F$ 交换且 $\|Tx-y\|<s$。每次细化后，要么所有后续细化都有这样的 $T$，要么在这一层找不到 $T$ 且这一层的半径至多为 $s/4$。依次处理可数个测试，每步使新旧球心间的距离加上新半径不超过旧半径的一半。各阶段的向量收敛到一个单位向量 $z$，所有选出的投影都中心化 $\phi_z$。

$\mathrm{LocalCutProperty}$ 的内容如下。如果 $d$ 是不中心化 $\phi_z$ 的投影，就有 $\varepsilon>0$，使得对每个与 $d$ 交换且满足上述条件的有限族 $F$，都可以任意小地扰动 $z$ 为单位向量 $v$，同时增加一个投影 $p$，使新族仍满足条件且 $\|[d,p]v\|\ge\varepsilon$。关键是 $\varepsilon$ 不依赖于 $F$。

在此条件下，任何与所选投影全部交换的投影 $d\in R$ 都必须中心化 $\phi_z$。否则取 $s<\varepsilon/8$，令 $y$ 距 $dz$ 小于 $s/2$。相应测试不可能失败，因为该阶段的球心离 $z$ 足够近，且可以用 $d$ 自身作测试算子。选用上述局部扰动后仍有 $T$，满足 $\|Tv-dv\|<3s$。由于 $p$ 中心化 $\phi_v$，有 $\|(d-T)pv\|\le\|(d-T)v\|$。再用 $Tp=pT$，得到 $\|[d,p]v\|\le2\|(d-T)v\|<6s$，矛盾。

[CentralLimit.lean](SWStart/CentralLimit.lean) 将所得投影族扩充到极大。借助自伴算子的投影逼近，$R$ 中与这个极大族交换的算子构成极大交换星子代数，且每个元素都中心化 $\phi_z$。

### 3.25　从近似中心化到精确中心化

令 $E_p(a)=pap+(1-p)a(1-p)$。在具有足够多重数的表示上，若

$$
\left|\phi_x(a)-\phi_x(E_p(a))\right|<3r^2/4
\qquad (a\in R,\ \|a\|\le4),
$$

则有单位向量 $v$，满足 $\|x-v\|<2r$ 及 $\phi_v=\phi_x\circ E_p$。[PinchState.lean](SWStart/PinchState.lean) 先用 $R'$ 中的正交等距元 $s,t$ 令 $y=s p x+t(1-p)x$。它实现压缩后的态。对 $a=T^*T$ 应用误差界，再使用第 3.16 节中的等距元匹配，把 $y$ 移到 $x$ 的邻域内。所有与 $p$ 交换、原先中心化 $\phi_x$ 的投影仍中心化 $\phi_v$，而 $p$ 自身也中心化 $\phi_v$。向量变动造成的交换子范数损失至多为 $2\|x-v\|$。

[FinitePinching.lean](SWStart/FinitePinching.lean) 沿有限族 $F$ 逐次作上述压缩。得到的映射 $E$ 保持 $\phi_x$，不增大范数，且关于 $R\cap F'$ 是双模映射。对 $d\in R\cap F'$，用 $E(a)$ 替换 $a$ 不改变 $\phi_x([d,a])$。在 $R\cap F'$ 中找到的 $p$ 若满足上述误差界，因 $E$ 的双模性，同样的界也在 $R$ 上成立。这消除了对有限族的显式依赖。

[UniformDetection.lean](SWStart/UniformDetection.lean) 通过可数直和实现所需的重数。利用矩阵单位证明放大后代数等于其双交换子。由放大后的极大交换星子代数取原像，得到第 3.23 节的正规态条件。

### 3.26　几乎固定一个向量的酉算子对

对 $R=S'$，令 $G$ 由所有 $u v$ 组成，其中 $u\in R$、$v\in R'$ 都是酉算子。给定单位向量 $x$，称 $z$ 满足稳定性条件，如果

$$
\forall\varepsilon>0\ \exists\delta>0\ \forall w\in G,\quad
\|wx-x\|<\delta\ \Longrightarrow\ \|wz-z\|<\varepsilon .
$$

**向量对称性** $\mathrm{PairSymmetry}$ 要求对每个可分表示成立以下命题。若 $z$ 满足稳定性条件，并且可以由 $a x$ 任意逼近，其中 $a\in R$ 是自伴收缩算子，则

$$
\langle z,T x\rangle=\langle x,T z\rangle\quad(T\in R).
$$

[SupportedTrace.lean](SWStart/SupportedTrace.lean) 的 `realImage_exact` 利用弱算子极限把逼近加强为 $z=a x$。上述对称等式等价于 $a$ 中心化 $\phi_x$。第 3.30 至 3.41 节从稳定性推出这个等式。

[NearMeans.lean](SWStart/NearMeans.lean) 从投影 $d\in R$ 作用后的 $d x$ 出发。对每个 $t>0$，把满足 $\|wx-x\|<t$ 的 $w d x$ 作有限次中点平均。在 $t$ 趋零时取渐近极小范数列，平行四边形恒等式给出 Cauchy 性。若 $g$ 几乎固定 $x$，把整个平均左乘 $g$ 只增加很小的允许误差，极小性又给出极限向量 $z$ 的稳定性。由 $w d x = (u d u^*) w x$ 可知，$z$ 满足上述自伴收缩算子逼近条件。

若有 $\mathrm{PairSymmetry}$，由对称等式对任意 $a\in R$ 得到

$$
|\phi_x([d,a])|\le 2\|a\|\|z-dx\|.
$$

因此，若左侧至少为 $c>0$，且 $\|a\|\le L$，可以找到使 $x$ 移动任意小、使 $dx$ 移动有统一正下界的 $w$。这一结论中的下界只取决于 $c,L$。

### 3.27　从酉算子对到单个投影

[PairSlices.lean](SWStart/PairSlices.lean) 先把酉算子对拆为实部和虚部。至少有一对自伴收缩算子 $X\in R$、$Y\in R'$ 在 $dx$ 上的距离保留了原下界的一半，在 $x$ 上仍可任意接近。对阈值 $0\le s<t\le1/8$，选 $X,Y$ 的上谱投影 $p,q$。在 $(1-p)q$ 的值域上比较二次型，得到

$$
(t-s)\|(1-p)q x\|\le\|(X-Y)x\| .
$$

[CutSeparation.lean](SWStart/CutSeparation.lean) 利用恒等式

$$
\|(p-q)x\|^2=\|px\|^2-\|qx\|^2+2\|(1-p)q x\|^2.
$$

若相邻阈值的一对投影在 $x$ 上相距至少 $\delta$，又把右侧最后一项控制到 $\delta^2/2$ 以下，则投影后向量的范数平方至少减少 $\delta^2/2$。交替使用 $X$ 和 $Y$，次数超过 $2/\delta^2$ 就会矛盾。因此可以使一对投影在 $x$ 上任意接近。

还必须同时保留在 $dx$ 上的位移。若所有在 $x$ 上足够接近的投影对在 $dx$ 上都相距至多 $\varepsilon$，则把 $X$ 替换为 $\frac43(X-p+\frac12)$，对 $Y$ 作相同替换，仍为自伴收缩。若原来在 $dx$ 上的位移下界为 $k\ge8\varepsilon$，替换后下界增加至少 $\varepsilon$。迭代将超过 $2\|dx\|$，矛盾。

[PairDetection.lean](SWStart/PairDetection.lean) 由 $q\in R'$ 得 $\|[d,p]x\|\ge\|(p-q)dx\|-\|(p-q)x\|$，并由 $a-E_p(a)=[p,[p,a]]$ 得压缩误差至多为 $16\|(p-q)x\|$，其中 $\|a\|\le4$。这就给出了第 3.25 节所需的投影。

### 3.28　已排除的迹角

[SupportedTrace.lean](SWStart/SupportedTrace.lean) 的 `exclude_commutant_trace_corner` 直接在 `FactorInputs` 下排除了限制表示可数放大后的交换子 $R$ 中存在投影 $p$ 和单位向量 $z$，使 $p z=z$ 且 $\phi_z$ 在 $pRp$ 上为迹。证明从单投影族 $\{p\}$ 出发。任何与 $p$ 交换的投影都可以压缩到该角上检验中心化，因而可以扩充到极大投影族后应用第 3.20 节。这与早先 `exclude_trace_corner` 对双交换子的结论所涉及的代数不同。两者都没有断言每个因子存在这样的角。

### 3.29　从有限投影得到迹角

令 $N=\sigma(B)'$。在 [MvNBasic.lean](SWStart/MvNBasic.lean) 中，$e$ 有限指没有真子投影与自身 Murray–von Neumann 等价。这个定义只涉及投影和偏等距元。推出角上存在迹向量需要另作证明。

[MvNCompare.lean](SWStart/MvNCompare.lean) 到 [MvNTrace.lean](SWStart/MvNTrace.lean) 证明，在可分因子表示中，$N$ 内的非零有限投影在可数放大上给出一个单位向量。它满足右侧迹条件，还可以在原投影的放大所确定的角上检验迹性。见 `mvn_finite_right_trace`、`mvn_tracial_corner`。第 3.28 节据此排除非零有限投影。

[MvNInfinite.lean](SWStart/MvNInfinite.lean) 转向等距元的存在性。给定任意非零投影 $p$，可以取 $u_i$，使

$$
u_i^*u_i=1,\qquad p u_i=u_i,\qquad u_i^*u_j=0\quad(i\ne j).
$$

[MvNRight.lean](SWStart/MvNRight.lean) 处理另一侧。若命题 4.2 产生满足 `FactorInputs` 的反例，这个条件在 $N$ 和 $N'$ 上都会成立。`mvn_no_trace_of_infinite` 保留的数学问题是对这样的因子构造正规态和极大交换子代数。

### 3.30　支撑压缩与有限列估计

[StandardPair.lean](SWStart/StandardPair.lean) 在两侧循环子空间上压缩酉算子对。对于 $R=S'$ 和单位向量 $x$，只需在 $Rx$、$R'x$ 都稠密时证明向量对称性。`realImage_exact` 使待检验的向量可以准确写成 $a x$，其中 $a\in R$ 是自伴收缩算子。

[Rademacher.lean](SWStart/Rademacher.lean) 与 [PairedColumns.lean](SWStart/PairedColumns.lean) 把稳定向量性质推广到有限列。取 $a_i\in R$、$b_i\in R'$。要求两列各自的行平方和与列平方和的范数都不超过 $C$。设

$$
E(y)=\sum_i\|(a_i-b_i)y\|^2+\sum_i\|(a_i^*-b_i^*)y\|^2.
$$

对稳定向量 $z$ 及任意 $\varepsilon>0$，存在 $\delta>0$，使 $E(x)\le\delta$ 推出 $E(z)<\varepsilon$。同一个 $\delta$ 适用于所有有限指标集。这一量词次序在 `StableVec.paired_columns` 的签名中可以直接检查。

### 3.31　有界模算子与实投影

以下记 $R=S'$，$x$ 为循环分离单位向量。在底层实 Hilbert 空间中，记 $P$ 为到 $\overline{R_{\mathrm{sa}}x}$ 的正交投影，$Q=-iPi$。令

$$
D=P+Q-1,\qquad L=P-Q,\qquad F=(1-D^2)^{1/2}.
$$

[RealPlanes.lean](SWStart/RealPlanes.lean) 和 [PolarPlane.lean](SWStart/PolarPlane.lean) 验证 $D$ 复线性、$L$ 共轭线性，且 $L^2=1-D^2$、$DL=-LD$。利用两个轨道稠密证明 $F$ 单射且值域稠密。在该值域上规定 $J(Fy)=Ly$，再延拓，得到反酉对合 $J$，满足 $Jx=x$、$JD=-DJ$。这里的 $D$ 是有界自伴收缩算子。

[PlaneExchange.lean](SWStart/PlaneExchange.lean) 的 `solve_planeEquation` 处理自伴收缩算子 $b\in R'$。对于每个实数 $t$，它给出自伴收缩算子 $a\in R$ 满足

$$
a-DaD+it(Da-aD)=LbL=F(JbJ)F.
$$

这一步采用 [Rieffel 与 Van Daele 的有界算子证明](https://msp.org/pjm/1977/69-1/pjm-v69-n1-p17-s.pdf) 的思路。工程中分别验证实压缩、内积恒等式及方程的求解。

### 3.32　从方程恢复模共轭

[Pencil.lean](SWStart/Pencil.lean) 将 $it$ 换为开单位圆盘中的复参数，构造幂级数解。利用逐层的平方和估计得到系数界，利用 $D^n$ 的强收敛得到解的唯一性。对交换子取矩阵系数，就能把纯虚参数下的交换关系延拓到实参数。

[ModCalc.lean](SWStart/ModCalc.lean)、[Wave.lean](SWStart/Wave.lean)、[Symbol.lean](SWStart/Symbol.lean) 和 [Conjugate.lean](SWStart/Conjugate.lean) 处理连续函数演算及端点。记 $U_s$ 为对应于 $\exp(is\operatorname{atanh}D)$ 的酉算子。由于 $\operatorname{atanh}$ 在两端发散，构造时先在稠密的局部谱向量上进行计算，再作有界延拓。`azConjugate` 由上述方程推出 $U_s(JbJ)U_s^*\in R$。

取 $s=0$ 得到 $JR'J\subseteq R$，反向所需的包含由 `PlaneData.mirror_mem` 给出。`standard_modular` 因而能在只给定两个稠密轨道的情况下构造 `StandardModular`。这里没有将 Tomita 定理作为主定理的假设。

### 3.33　稳定代数的中心判据

令 $K$ 为稳定向量组成的闭子空间，$p$ 为到 $K$ 的正交投影。在本节单独记 $B=R\cap\{p\}'$，它是 [StableAlgebra.lean](SWStart/StableAlgebra.lean) 中的 `stableAlgebra`。对 $a\in R$，有

$$
a\in B\quad\Longleftrightarrow\quad a x\in K\text{ 且 }a^*x\in K.
$$

`stable_expectation` 给出 $b\in B$，使得 $p a x=b x$ 和 $p a^*x=b^*x$ 同时成立。对 $a\in B$ 自伴，[StableCentre.lean](SWStart/StableCentre.lean) 的 `StandardModular.center_sa_iff` 进一步给出

$$
D(a x)=0\quad\Longleftrightarrow\quad \forall b\in B,\ ab=ba.
$$

因此，只需证明稳定代数交换。以下各节沿用 $B$ 表示稳定代数，直至最后一节再回到命题 4.2 和定理 1.2。

### 3.34　从非交换中心角取出任意模频率

假设 $B$ 非交换。[FreqCorner.lean](SWStart/FreqCorner.lean) 构造非零中心投影 $e$，使每个非零中心子投影 $z\leq e$ 都有 $z B$ 非交换。这是 `FreqNonabelian` 的精确含义。记

$$
\sigma_t(a)=U_t a U_t^*,\qquad
D=\tanh\theta,\qquad U_t=\exp(it\theta).
$$

这里 $\theta$ 只用来说明频率坐标，Lean 实现使用有界算子 $D$ 的连续函数演算。向量 $y$ 具有频带 $I$，指凡在 $I$ 上消失的连续谱测试函数，作用于 $y$ 都给出零，详见 `AzBand`。相应的算子滤波为 $\int k(t)\sigma_t(a)\,dt$，按它在每个向量上的作用定义。

[BandProduct.lean](SWStart/BandProduct.lean) 证明频带相乘时中心相加、半宽相加。[FreqSpectrum.lean](SWStart/FreqSpectrum.lean) 证明 `FreqNonabelian.available`。其要点是，如果零点附近存在频谱空隙，则足够窄的零频部分都在中心。通过截取中心角、取乘积和伴随，可以在小带上检验这种刚性。在没有交换直和项的中心角上可以取得任意接近零的非零频率，再由乘积和频带缩小得到每个实频率。

### 3.35　归一化与第二个流

设 $J$ 是模共轭，$r=\exp s$。近似频率用向量差

$$
\operatorname{radFreq}(T)=Tx-rJ(T^*x)
$$

衡量。[FreqSeeds.lean](SWStart/FreqSeeds.lean) 和 [Normalization.lean](SWStart/Normalization.lean) 在上述角上给出一致有界的序列 $T_n$，满足 $eT_n=T_n$、$\operatorname{radFreq}(T_n)\to0$，并且按弱算子拓扑有

$$
T_n^*T_n\longrightarrow e,\qquad T_nT_n^*\longrightarrow r^{-2}e.
$$

[FrequencyLink.lean](SWStart/FrequencyLink.lean) 中的 `FreqLink` 要求每个给定范数界和误差都可以选取统一的频率容差。只要 $T\in B$ 满足该界、$eT=T$ 且近似频率误差小于容差，就有 $\|(aT-Tb)x\|$ 小于指定误差。这样得到的 $b$ 在 $e$ 上唯一。在 $1-e$ 上令 $b=a$，记 $b=\beta_s(a)$。归一化序列的作用之一就是保证这种唯一性。

[BetaAction.lean](SWStart/BetaAction.lean)、[BetaIsometry.lean](SWStart/BetaIsometry.lean)、[BetaContinuity.lean](SWStart/BetaContinuity.lean) 给出保持乘法、伴随、范数和强连续性的作用。[BetaModular.lean](SWStart/BetaModular.lean) 证明 $\beta$ 与 $\sigma$ 交换。两个作用逐点固定中心，它们在向量 $x$ 上保范数。

### 3.36　两个频带的联合局部化

对强连续、一致有界的算子族 $A(t)$，[BetaTest.lean](SWStart/BetaTest.lean) 通过可积向量函数 $w$ 定义第二种频带。若

$$
\int e^{ist}w(t)\,dt=0\quad(s\in[p-q,p+q])
\qquad\Longrightarrow\qquad
\int A(t)w(t)\,dt=0,
$$

就说 $A$ 满足这一区间的测试。对 $\beta_t(a)$ 和 $\beta_t(a^*)$ 分别使用中心为 $p$ 和 $-p$ 的测试。对于乘积，按次序使用两次测试即可。若 $w$ 在两个频带之和上消失，就对第一频带中的每个 $s$ 将第二个测试用于 $e^{ist} w(t)$。

[BetaFourier.lean](SWStart/BetaFourier.lean) 用 Fejér 反演处理所有频率上都为零的向量测试。[BetaConv.lean](SWStart/BetaConv.lean) 将滤波与卷积联系起来，[BetaFix.lean](SWStart/BetaFix.lean) 证明变换在给定频带上等于一的滤波保持该频带的元素。[BetaCover.lean](SWStart/BetaCover.lean) 用紧集的有限覆盖将局部消去拼成全局消去。

这样得到 [BetaSecond.lean](SWStart/BetaSecond.lean) 的 `BetaSource.second`。点 $(r,p)$ 是联合频率，指任给半宽 $q>0$，都存在非零 $a\in eB$，使 $a x$ 的模频带在 $[r-q,r+q]$，同时 $a$ 的第二频带在 $[p-q,p+q]$。取出的 $a$ 可以依赖 $q$。以下要证明每个这样的点都满足

$$
rp\in\pi\mathbb Z.
$$

### 3.37　逐个频率的平移与采样

先给定 $0<q\leq1$ 和一个上述的 $a$。用模流平移 $g$，再用时间核 $k$ 滤波，使频窗中心为 $s$、半宽为 $0<\delta\leq q$，得到算子 $Y_s$。由 [BetaPacket.lean](SWStart/BetaPacket.lean) 中的 `StandardModular.packet_zero`，

$$
|s-r|>q+\delta\quad\Longrightarrow\quad Y_s=0.
$$

因此有贡献的 $s$ 一律满足 $|s|\leq M=|r|+2$。频带局部化还给出 $Y_s$ 的第二频带仍在 $[p-q,p+q]$。

这里的技术难点是，对有限组采样点 $s_i$，需要分别用不同的 $\beta_{s_i}$ 作用于 $Y_{s_i}$。固定一个 $v$ 时，$\beta_v$ 保持正算子和与范数，从而保持加权列界。为允许 $v$ 随 $i$ 变化，取一个在第二频带上等于一的平顶窗，记其时间核为 $l$。平移可写成

$$
\beta_s(T)y=\int l(v-s)\beta_v(T)y\,dv.
$$

[PulseEnvelope.lean](SWStart/PulseEnvelope.lean) 用同一可积函数控制所有 $|s|\leq M$ 的平移核。对 $T=Y_{s_i}^*$ 及相应的平方根权重应用 [PulseColumn.lean](SWStart/PulseColumn.lean) 中的加权 Cauchy 不等式，得到所需的行界。指数权重 $\exp(2s_i)$ 在支撑内至多为 $\exp(2M)$。

固定 $a$ 之后，[PacketSample.lean](SWStart/PacketSample.lean) 中的有限采样和 `StandardModular.rad_packet` 给出如下估计。令 $F_b$ 为非负 Fejér 权重，$V=\int |k(u)|^2du>0$。对每个 $\varepsilon>0$，可以让 $\delta$ 足够小，使得对所有平移 $g$ 和所有 $b>0$ 都有

$$
\int F_b(s)\|(Y_s a-\beta_{-s}(a)Y_s)x\|^2ds\leq\varepsilon V.
$$

这里有时先固定 $q$ 和 $a$，再选 $\delta$。这个量词次序允许采样常数依赖 $a$。

### 3.38　去掉 Fejér 权重及控制误差

取 $\alpha>0$。先缩小联合频带的半宽 $q$，再选择非零 $a$。使得 $\lambda=\exp(-ipr)$ 满足 $|e^{-ips}-\lambda|\leq\alpha$ 对所有 $|s-r|\leq 2q$ 成立。用平顶窗的核差估计，还可以安排非负可积函数 $W$ 满足 $\int W\leq\alpha$ 和

$$
|l(v+s)-e^{-ips}l(v)|\leq W(v)
\qquad (|s|\leq M).
$$

这一步由时间核的缩放、平移连续性及支配收敛保证。对 $Y_s x$ 使用带权 Cauchy 不等式，得到

$$
\big\|(\beta_{-s}(a)-e^{-ips}a)Y_s x\big\|^2
\leq \alpha\int W(v)\|\beta_v(a)Y_s x\|^2dv.
$$

记 $K(t)=|k(t)|^2$，故 $K$ 非负且偶，积分为 $V$。另记

$$
P(u)=\|\sigma_u(a)a x-\lambda a\sigma_u(a)x\|^2,\quad
Q(u,v)=\|\beta_v(a)\sigma_u(a)x\|^2.
$$

把误差分成频率包的交换误差、平顶窗的平移误差和标量相位误差，分别使用系数 $2,4,4$。核差的双重积分估计见 [PulseIntegral.lean](SWStart/PulseIntegral.lean)。[BetaEnergy.lean](SWStart/BetaEnergy.lean) 对右端的两项乘积用 [FejerEnergy.lean](SWStart/FejerEnergy.lean) 中的 `azEnergyBound`。对左端用 `azEnergyLimit` 令 $b\downarrow0$。所得结论对所有 $g$ 成立，

$$
\begin{aligned}
\int K(t)P(t+g)dt
  &\leq 2\varepsilon V \\
  &\quad+4\alpha\int W(v)\left(\int K(t)Q(t+g,v)dt\right)dv\\
  &\quad+4\alpha^2\int K(t)Q(t+g,0)dt .
\end{aligned}
$$

[BetaBound.lean](SWStart/BetaBound.lean) 中的 `BetaSource.packet_estimate` 保留了乘积项，下一步可以和左端同时对同一个中心量进行比较。

### 3.39　对称平均消去中心质量

令 $z$ 为 $a^*a$ 的中心平均，即 $zx$ 为 $a^*a x$ 在 $U_t$ 不变向量空间上的正交投影。见 [CentralAverage.lean](SWStart/CentralAverage.lean)。记 $C=\|zx\|^2$。因为 $x$ 自身不变，$\langle x,zx\rangle=\|a x\|^2$。非零性和分离性给出 $C>0$。

用有限个模平移的凸组合逼近 $zx$，再取两个独立平移的差，得到对称的有限分布 $(g_i,w_i)$。算子范数一致有界，$R'x$ 稠密，故在 $x$ 上的逼近可传到固定向量 $a x$ 上。由于两种流都保留中心元、彼此交换，选取的平移分布同时满足

$$
\frac C2\leq\sum_i w_i\|\sigma_{t+g_i}(a)a x\|^2\leq\frac{3C}2,
\qquad
\frac C2\leq\sum_i w_i Q(t+g_i,v)\leq\frac{3C}2
$$

对所有 $t,v$ 成立。精确陈述见 `BetaSource.freq_symmetric`。

对 $|\lambda|=1$ 和向量 $y,b$，恒等式
$(1-\lambda^2)y=(y-\lambda b)+\lambda(b-\lambda y)$
把相位差归约到两个次序的乘积误差。由于平移分布对称、$K$ 是偶函数，两个次序的积分有相同的上界。因此

$$
|1-\lambda^2|^2\, V\,C/2
\leq 4(2\varepsilon V+12\alpha^2 V C).
$$

先约去 $V>0$，再在固定 $a$ 和 $C>0$ 时令 $\varepsilon$ 趋于零。可得 $|1-\lambda^2|^2\leq96\alpha^2$。最后令 $\alpha$ 趋于零，得到 $\lambda^2=1$，亦即 $rp\in\pi\mathbb Z$。这个次序不要求不同带宽下的 $a$ 有统一的中心质量下界。见 [BetaConclusion.lean](SWStart/BetaConclusion.lean) 中的 `BetaSource.phase`。

### 3.40　从相位条件到稳定代数交换

[FreqJointGeometry.lean](SWStart/FreqJointGeometry.lean) 和 [FreqMixed.lean](SWStart/FreqMixed.lean) 处理联合频率的几何限制。若某个联合点的两个坐标均非零，则在它的小邻域内 $rp$ 只能取一个格点值。截到非零中心投影下，再借助可加的频带和零轴上的小频率，可构造两个联合点，它们的一个坐标几乎一致，另一个坐标有严格的偏移。几何引理排除这种可能。于是第二频带避开零的元素都在中心，这是 `FreqSecond.center`。

中心被 $\beta$ 逐点固定，所以避开零的 $\beta$ 滤波结果既固定又必须为零。[BetaPhase.lean](SWStart/BetaPhase.lean) 中的 `filter_eq_of_off` 进一步证明，两个变换在零点附近相同的滤波核，在 $eB$ 上给出相同算子。令零频窗宽趋于无穷，得到原算子。再令宽度趋于零，用平移差估计得 $\beta_s(a)=a$，最后利用 $1-e$ 上的定义推广到整个 $B$。这一步在 [BetaIdentity.lean](SWStart/BetaIdentity.lean) 的 `BetaSource.fixed_of_phase` 中汇合。

[MixProjection.lean](SWStart/MixProjection.lean) 和 [Expectation.lean](SWStart/Expectation.lean) 证明 $E(T)x=pTx$ 给出的稳定代数期望可在任意有限个向量上用有限凸平均逼近，且 $\|E(T)\|\leq\|T\|$。这里 $p$ 是第 3.33 节中的稳定投影。利用 [PacketLower.lean](SWStart/PacketLower.lean) 的非零交换子下界，[PacketFinish.lean](SWStart/PacketFinish.lean) 中的 `rad_packet_commute` 推出 $a\in eB$ 与每个 $b\in B$ 交换。这与非零角的选择冲突，故 $B$ 必交换。

### 3.41　回到原稿的三个结论

[Results.lean](SWStart/Results.lean) 由 `stable_abelian` 和 `no_trace_of_stable_abelian` 得出 `no_trace_step`。这里没有预设迹向量的存在、平坦延拓或另一个因子结构命题。`core_after_large` 随后给出 `proposition_4_2`，再分别应用 `main_of_core` 和 `local_of_core`，得到 `theorem_1_2` 和 `corollary_1_3`。每个陈述的原始定义、展开使用的示例和公理核查入口见 [SWStart.lean](SWStart.lean)。

[返回路线图](README.md)
