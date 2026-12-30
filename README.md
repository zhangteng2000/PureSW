# 《On the Stone–Weierstrass problem》的 Lean 4 证明

本工程形式化了 Teng Zhang 论文《On the Stone–Weierstrass problem》中的命题 4.2、定理 1.2 和推论 1.3。入口 [Results.lean](SWStart/Results.lean) 给出了下面的五条定理。所有类型都保留任意宇宙层级 `u`。

| Lean 定理 | 精确类型 | 内容 |
|---|---|---|
| `PureSW.theorem_1_2` | `MainStatement.{u}` | 定理 1.2，允许无单位元 |
| `PureSW.proposition_4_2` | `SeparableCase.{u}` | 命题 4.2，共幺且环境可分 |
| `PureSW.corollary_1_3` | `LocalStatement.{u}` | 推论 1.3，自伴元的右酉轨道判据 |
| `PureSW.no_trace_step` | `NoTraceStep.{u}` | 可数放大后没有迹向量的分支 |
| `PureSW.stable_abelian` | `StableAbelian.{u}` | 标准表示中的稳定代数交换性 |

“无条件”指没有额外的数学输入。原文各命题自身的假设均保留在对应的定义中。可在 [Basic.lean](SWStart/Basic.lean) 逐字核对三个目标，在 [AfterTrace.lean](SWStart/AfterTrace.lean) 核对无迹分支。主定理中的 $A/B$ 是赋予商范数拓扑的线性空间。$B$ 可分和 $A/B$ 可分组成析取。若两者均不可分，这里没有对原稿问题 1.1 作进一步断言。

## Main result

Let $B$ be a closed $C^*$-subalgebra of a possibly nonunital $C^*$-algebra $A$. Suppose that restriction to $B$ separates the pure states of $A$ together with the zero functional. If either $B$ or the Banach space quotient $A/B$ is separable, then $B=A$.

The proof of Theorem 1.2 is `PureSW.theorem_1_2`. The proof of Proposition 4.2 uses a different argument for the general case without a trace vector. The [proof guide](ProofGuide.md) explains this argument in Chinese. For the statements with their hypotheses written out, see [SWStart.lean](SWStart.lean).

## 快速验证

在已配置依赖的工程根目录中运行以下命令。

```powershell
lake build
lake env lean Audit.lean
```

入口 [SWStart.lean](SWStart.lean) 输出关键定义、定理类型和五条结论的公理依赖。[Signatures.txt](Signatures.txt) 和 [Audit.txt](Audit.txt) 是实际检查日志。可另外建一个 Lean 文件，直接让类型检查器检查每个目标的证明项。

```lean
import SWStart

open PureSW
universe u

example : NoTraceStep.{u} := no_trace_step
example : SeparableCase.{u} := proposition_4_2
example : MainStatement.{u} := theorem_1_2
example : LocalStatement.{u} := corollary_1_3

#print axioms PureSW.no_trace_step
#print axioms PureSW.proposition_4_2
#print axioms PureSW.theorem_1_2
#print axioms PureSW.corollary_1_3
```


## 工具链与复核方式

使用 Lean 4.35.0 和 mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。本机用上述版本的已有 mathlib 编译缓存，逐个模块执行 Lean，随后检查项目入口和 `Audit.lean`。另外将各模块按依赖顺序合并，直接依赖 mathlib 再做一次整体检查，Lean 返回码为 0。逐条公理检查的原始输出见 [Audit.txt](Audit.txt)。共计 272 个证明模块，单文件版合计 51,680 行。2,275 条公开定理均已逐条检查。Lean 还报告了未使用的变量、策略写法及已弃用的引理名等警告。公理检查中只出现 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorry`、`admit` 或自设公理。工程入口还给出按原命题假设展开的类型检查示例。

### 单文件的内核重放

本次将单文件保存为临时模块 `BundleFinal56`。在已设好 mathlib 搜索路径的环境中，先用 Lean 编译，再用同一工具链的 `leanchecker` 在已有依赖上重放该模块。两条命令均返回 0。交付时仅改文件名，内容保持不变。

```powershell
lean -o BundleFinal56.olean BundleFinal56.lean
$env:LEAN_PATH = "$PWD;" + $env:LEAN_PATH
leanchecker -v BundleFinal56
```

交付文件 `PureSW_All.lean` 的 SHA-256 为 `af0fdedc91024c028d56a3eb6c82740c66b4dc3a540a4ba6e095129ff2e3abfb`。在 PowerShell 中可以运行 `Get-FileHash .\PureSW_All.lean -Algorithm SHA256`。校验值按原文件的 UTF-8 编码及 CRLF 换行计算。若 Git 或编辑器自动转换换行，字节校验值会随之改变。

### 第一次运行

解压后，在包含 `lakefile.toml` 的 `PureSW` 目录运行。首次解析和取得依赖需要 Git、Lean 的工具链管理器及网络。项目没有附带大型依赖、编译缓存或机器专用路径。本次没有在空环境中从网络重新安装。配置可对照 [Lean 的 Lake 手册](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) 和 [mathlib 工程说明](https://leanprover-community.github.io/install/project.html)。

```powershell
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

首次解析后保留 `lake-manifest.json`。日常运行最后两条命令。在已有同版本 mathlib 的工程中可复制 `SWStart/` 文件夹、`SWStart.lean` 及 `Audit.lean`，并把 `SWStart` 注册为 Lean 库。单文件版 `PureSW_All.lean` 可置于同一版本的 mathlib 工程中，运行 `lake env lean PureSW_All.lean`。该文件只导入 mathlib，末尾输出五条关键结论的类型和公理依赖。

## 原文与形式化目标

行号从稿件第一行 `\documentclass` 开始，跨版本定位可以查找 `\label`。

| 稿件位置 | 要证明的数学陈述 | 形式化时不可遗漏的条件 |
|---|---|---|
| 命题 4.2 `p:separable`，2222–2445 | 共用单位元，$A$ 可分，$B$ 分离 $P(A)$，则 $B=A$ | 只在这里预设 $A$ 可分。可对任意子代数 $C$ 重新实例化此命题 |
| 定理 1.2 `t:main`，157–163、2818–2882 | $B$ 分离 $P(A)\cup\{0\}$，且 $B$ 或 Banach 空间 $A/B$ 可分，则 $B=A$ | $A$ 和 $B$ 都可无幺。保留“或”，不要求 $B$ 为理想 |
| 推论 1.3 `c:local`，173–179、2884–2974 | 共用单位元，$B$ 分离 $P(A)$，$a=a^*$ 时，$a\in B\iff\{au+B:u\in\mathcal U(B)\}$ 可分 | 右轨道在商范数下可分。不能用整个商可分代替 |

所有证明都在 Lean 源码中给出。这里采用了一条替代证明，特别是命题 4.2 中的无迹因子分支。原稿的各类型分解、交叉积表示和外部引用没有逐项翻译。下面按数学依赖次序列出可核对的入口。[ProofGuide.md](ProofGuide.md) 给出详细论证。

## 从无迹因子到主定理

1. [StableCentre.lean](SWStart/StableCentre.lean) 将一对酉算子的稳定向量对称性归约到稳定代数交换性。用 [Conjugate.lean](SWStart/Conjugate.lean) 中证明的有界模理论建立标准表示。
2. [FreqCorner.lean](SWStart/FreqCorner.lean) 从非交换部分中取一个没有非零交换中心直和项的角。[FreqSeeds.lean](SWStart/FreqSeeds.lean) 和 [Normalization.lean](SWStart/Normalization.lean) 提供这个角上的全部频率及归一化列。
3. [BetaSource.lean](SWStart/BetaSource.lean) 构造第二个流 $β$，它和模流 $σ$ 交换。用 [BetaSecond.lean](SWStart/BetaSecond.lean) 同时控制两种频带，用 [BetaPhase.lean](SWStart/BetaPhase.lean) 将问题化为联合频率的相位条件。
4. 对窄带非零元进行采样，在时间方向使用对称的有限平移平均。这样得到 $st\in\pi\mathbb Z$，其中 $s,t$ 是联合频率的两个坐标。由 [FreqMixed.lean](SWStart/FreqMixed.lean) 的中心性结论，$β$ 的所有非零频率消失，因而 $β$ 为恒等作用。
5. [PacketLower.lean](SWStart/PacketLower.lean) 的频率包下界和 [Expectation.lean](SWStart/Expectation.lean) 的稳定投影平均估计迫使这个角为零。[Results.lean](SWStart/Results.lean) 将交换性结论代入 `no_trace_of_stable_abelian`。
6. [Obstruction.lean](SWStart/Obstruction.lean) 的 `core_after_large` 合并无迹情形和其他已证分支，得到命题 4.2。[Reflection.lean](SWStart/Reflection.lean) 由此推出定理 1.2 及推论 1.3。

## 证明定位表

以下行号来自本次编译的源文件。所有名称都在 `PureSW` 命名空间内。

| 名称 | 模块 | 模块行号 | 单文件行号 |
|---|---|---:|---:|
| `MainStatement` | [Basic](SWStart/Basic.lean) | 40 | 70 |
| `SeparableCase` | [Basic](SWStart/Basic.lean) | 58 | 88 |
| `LocalStatement` | [Basic](SWStart/Basic.lean) | 143 | 173 |
| `LargeFlatStep` | [TwoSteps](SWStart/TwoSteps.lean) | 63 | 10287 |
| `NoTraceStep` | [AfterTrace](SWStart/AfterTrace.lean) | 53 | 11643 |
| `StableAbelian` | [StableCentre](SWStart/StableCentre.lean) | 229 | 29879 |
| `StandardModular.full_beta` | [BetaSource](SWStart/BetaSource.lean) | 41 | 43047 |
| `BetaSource.second` | [BetaSecond](SWStart/BetaSecond.lean) | 117 | 48283 |
| `StandardModular.rad_packet_commute` | [PacketFinish](SWStart/PacketFinish.lean) | 176 | 46060 |
| `BetaSource.fixed_of_phase` | [BetaIdentity](SWStart/BetaIdentity.lean) | 125 | 50639 |
| `BetaSource.moving_spin` | [BetaPulse](SWStart/BetaPulse.lean) | 126 | 51131 |
| `BetaSource.packet_estimate` | [BetaBound](SWStart/BetaBound.lean) | 19 | 51256 |
| `BetaSource.phase_estimate` | [BetaBound](SWStart/BetaBound.lean) | 59 | 51296 |
| `BetaSource.freq_lattice` | [FreqQuantization](SWStart/FreqQuantization.lean) | 100 | 51549 |
| `BetaSource.phase` | [BetaConclusion](SWStart/BetaConclusion.lean) | 21 | 51588 |
| `BetaSource.eliminate` | [BetaConclusion](SWStart/BetaConclusion.lean) | 32 | 51599 |
| `stable_abelian` | [Results](SWStart/Results.lean) | 14 | 51621 |
| `no_trace_step` | [Results](SWStart/Results.lean) | 20 | 51627 |
| `proposition_4_2` | [Results](SWStart/Results.lean) | 24 | 51631 |
| `theorem_1_2` | [Results](SWStart/Results.lean) | 28 | 51635 |
| `corollary_1_3` | [Results](SWStart/Results.lean) | 32 | 51639 |

## 从可分情形到主定理

### $B$ 可分

对每个 $a\in A$ 取 $C=C^*(B,a)$。依次证明 $B\le C$、$a\in C$、$C$ 可分。若 $C$ 上两个纯态在 $B$ 上一致，把它们分别纯延拓到 $A$，使用 $B$ 的分离性，再限制回 $C$。对 $(C,B)$ 用命题 4.2 得 $a\in B$。这里用的是**纯延拓存在**，无需假定纯态沿任意包含映射限制仍纯。

### $A/B$ 可分

引理 5.1 `l:reflection` 的可分子代数要同时满足两个条件。一个使 $C/(C\cap B)\to A/B$ 满射等距，另一个使 $C\cap B$ 分离 $P(C)$。[替代证明](ProofGuide.md)完整实现了这两个条件。下表保留原稿证明的数学依赖，供对照。Q1、Q2、Q4 中可数右作用族的部分和 Q7 已直接实现。Q3–Q6 中的双对偶、原子部分及 Jordan 分解路线由替代证明绕过，未逐条形式化。

| 任务 | 原稿行号 | 输入、输出及检查点 |
|---|---|---|
| Q1　构造 $C$ | 2611–2651 | 取 $A/B$ 可数稠密集的代表元和给定种子 $U_0$。每一轮为 $C_n$ 的可数稠密集中的每个 $x$，加入 $B$ 中到 $x$ 的距离小于 $\operatorname{dist}(x,B)+1/(j+1)$ 的元，再取生成闭星子代数。证明 $C=\overline{\bigcup_n C_n}$ 可分 |
| Q2　证明等距满射 | 2652–2674 | 距离函数是 1-Lipschitz，故稠密集上的距离相等推广到 $C$。商映射等距，像因完备而闭，又因代表元的选择而稠密，推出 $A=B+C$ |
| Q3　支撑投影 | 2447–2540 | 由纯延拓性质和文稿引用的 BC98 得原子部分相同。令 $e$ 为自伴 $h\in B^\perp$ 的 $\lvert h\rvert$ 的支撑上确界，证 $e\in Z(A^{**})\cap B^{**}$ 且 $ez_{\rm at}=0$，故 $eA^{**}$ 无非零极小投影 |
| Q4　选择种子 | 2541–2610、2675–2699 | 右乘酉元在 $A/B$ 上诱导等距变换。取逐点范数稠密的可数族 $U_0$。用弱星聚点和 $h$ 的符号算子证 $\overline{C^*(eU_0,e)}^{w^*}=eB^{**}$。将该 $U_0$ 送入 Q1、Q2，推出 $\overline{eC}^{w^*}=eA^{**}$ |
| Q5　Jordan 分解 | 2700–2772 | 令 $h_0=\varphi-\psi$，分 GNS 等价和不等价证明其正部归一化后纯。借 Q2 构造消去 $B$ 的等范数自伴延拓 $h$。用最小范数分解的唯一性证明 $h_+$ 限制到 $C$ 等于 $(h_0)_+$ |
| Q6　保持分离性 | 2773–2811 | 对 $0\le\theta\le h_+$，由纯性和 Q4 的弱星稠密性推出 $\theta=t h_+$。于是得到 $eA^{**}$ 上的正规纯态，与 Q3 矛盾 |
| Q7　收尾 | 2837–2847 | 对 $(C,C\cap B)$ 调用命题 4.2 得 $C\subseteq B$。结合 $A=B+C$ 即得 $B=\top$。这一行只需 Q2 的满射性，Q5 仍然需要等距性 |

### 去除共同单位元

已按原稿 2848–2882 行外添单位元，包括 $A$ 或 $B$ 已有单位元时。代码证明 $B^+\subseteq A^+$，以及 $A^+$ 的纯态限制到 $A$ 为纯态或零泛函。分离性传递只需这一方向和限制的唯一性。再完成两条可分性传递，最后由 $B^+=A^+$ 取交得到 $B=A$。商空间只需构造 $A/B\to A^+/B^+$ 的连续满射。可以从 [mathlib 的单位化](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/CStarAlgebra/Unitization.html) 开始。


## 推论 1.3 的原稿思路与实现

原稿按字中 $a$ 出现的次数归纳。工程改为对两侧乘 $B$ 都稳定的集合使用 `Small.product`，再迭代取和、积、伴随与闭包，见 `Local.lean`。以下是与原稿核对时要检查的步骤。

- 从 $a\in B$ 推出右轨道为 $\{0\}$。逆向用 $a=a^*$ 与取伴随得到左轨道可分。左右乘 $B$ 中的酉元在商上诱导等距变换。
- 分别取左右轨道的可数稠密族。用原稿第 2905 行的三角不等式证明双边轨道有可数稠密集，代表元记为 $S$。
- 定义 $F_n$ 为至多含 $n$ 次 $a$ 的字的线性张成。归纳证明 $\overline{q(F_n)}$ 可分。展开 $\prod_i(s_i+b_i)$，含 $b_i$ 的项落入 $F_{n-1}$，其余乘积只有可数种。所有乘法先在 $A$ 中完成，最后才施加商映射。
- 得到 $C^*(B,a)/B$ 可分，再用纯延拓和定理 1.2，推出 $a\in B$。这里不要求 $B$ 可分。

