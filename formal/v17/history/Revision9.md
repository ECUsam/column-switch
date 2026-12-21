# Column Switch 的 Lean 证明与复核记录

CST2　匿名私稿　第九版　2026 年 12 月 20 日

**设置解析与首表列对应已经从执行记录导出。账本和阶段脚本也有了构造，但还需要证明具体执行如何提供每一步的证据。** 目前最强的两个入口是 `BearRun.paper` 和 `BearAgreement.paper`。适用范围为一次固定配置、一个事先选定的设置键、双 Bear 二次扩域上的 Swift 或 Dense16。

本版新增 49 个模块和 209 条命名定理及引理，累计 425 个模块、2006 条。文中省略 `CST2.` 前缀。原有 376 个 Lean 文件与第八版逐字相同。

## 第八版的四个前提现在在哪里

| 原前提 | 第九版的构造 | 还需由具体实现提供 |
|---|---|---|
| `completed` 和 `SamplerRead.Parsed` | `AuditProgram.graph`、`ReadGraph.correct`、`OpeningRun.iff_parsed` | 指定设置键和域元素编号。完整开口的定义直接检查图解析成功 |
| `cols` 和 `Columns` | `HeadRead.columns`、`OpeningRun.columns` | 开口中的物理行号、列宽和其余协议数据。矩阵列由同一份设置计算 |
| `JointLedger.Checks` | `AuditBookProfile.checks` | `AuditBookJoint.Evidence` 的局部扣费、键发放和登记证据 |
| `PhaseKeys.Desk` 和 `PhaseHook.Script` | `PhaseDesk.desk`、`PhaseVisit.compile`、`PhaseBuild.compile` | 首次读取前的状态解释器、费率、各阶段实际访问与解码证据、合法换码模型 |

前两项在新模型中不再是由调用者证明的命题。后两项将全局结论分解到单步操作。表中的差别决定了可以怎样引用结果。

## 概率界与失败事件

设 \(p\in\{2013265921,2130706433\}\)，\(\operatorname{char}(F)=p\)。Dense16 使用 \([p]\times[p]\simeq F\)，Swift 使用 \([p^2-1]\simeq F^\times\)。`BearRun.cardinal` 从编号双射推出 \(|F|=p^2\)。给定域大小也可用 `BearRun.standard` 得到一种数学编号。对每个 \(1\le t\le 2^{128}\)，在下述执行模型和局部证据下，`BearRun.paper` 给出

\[
 \Pr_{\mathrm{perm}}[\mathcal F] <
  0.875020\,t/2^{128}.
\]

`OpeningEvent.event` 定义了 \(\mathcal F\)。它要求存在一份成功解析的设置、返回列表中的真实位置和由该位置解出的开口。所有可见首表行及附加请求必须通过路径认证与解码，开口被接受，且 `PathOpening.success` 不成立。`OpeningEvent.exact_event` 证明这一事件与原接口 `CheckedLog.failed` 的布尔输出等价。未完成的设置不构成完整开口。若一个外部验证器可以在本模型解析失败时接受，还需要独立的实现一致性证明。

### 从查询到设置

`AuditLog.track` 在正向和逆向调用之后保存已回答的边。重复命中不会引入新边，预算截止保留截止前的图。`AuditTrace.exactLog` 对执行树归纳，`AuditProgram.graph` 将返回图与同一模拟样本的最终图逐点对应。`AuditErase.joint_failed` 证明对忽略新增日志的旧读取器，记录操作不改变失败概率。需要使用图的新事件则直接在记录程序上证明。

`ReadGraphPath` 按填充路径和 XOR 吸收规则读取边，缺失或有歧义即拒绝。`ReadGraphScan` 按需找下一个字，读到成功结果即停止。`ReadGraph.correct` 在合法历史上证明

\[
 \mathsf{parse}(G)=\mathsf{some}(x)
 \quad\Longleftrightarrow\quad
 \mathsf{Parsed}(G,x).
\]

`ReadGraph.stable` 说明随后向图中添加一致记录不会改变已完成结果。`ReadGraphFramesExact.realization` 还构造了一个实际发出查询的有限程序。从空图开始，在预算足够时吸收一次填充键再挤出 \(n\) 次，共调用 \(|\mathrm{padded}|+n\) 次，得到 \(n+1\) 个块。程序的返回值与最终图解析器完全一致，包括抽样未完成的情况。这一构造预先指定块数。解析器按需消费不等于实际程序已经实现提前停止发起查询。

每个 168 字节块在 Dense16 中分为 42 个小端 32 位字，在 Swift 中分为 21 个小端 64 位字。前者用低 31 位分别拒绝采样两个坐标，后者用低 62 位拒绝采样非零元素编号。第八版的 `FramedRates.dense` 与 `FramedRates.swift` 给出任一已完成前缀导致三表列表界失效的概率上界，分别为 \(3/2^{164}\)、\(3/2^{165}\)。它们是单键、单配置的无条件设置事件界。

### 从记录到矩阵列

`OpeningFile.Format` 给出有限记录列表、单项解包器和叶子解码器。`OpeningFile.Index` 只索引真实位置上成功解包的项。`OpeningFile.complete_iff` 排除了伪造位置和默认开口，`shared` 证明同一返回结果里的所有完整开口使用同一设置。`OpeningRun.unique` 进一步证明该设置与图上的任何成功解析一致。

对行号嵌入 \(a\) 和高位在前的二进制序号 \(\iota\)，可见列直接定义为
\[
 D_j(v)=G_{a(j),\iota(v)} .
\]
`HeadRead.onto` 给出投影满射，`HeadRead.all` 证明 14 位坐标覆盖全部 16,384 列。较小宽度取前缀。实际列、阈值、表长、列表上限 2530 和锚点参数 \(7\cdot2^{53}\) 同时对齐。`HeadAuth.route` 对相同的物理行号取包装节点的固定子边，再走 16 位地址。`OpeningEvent.full` 检查对应叶子是否恰好解码成开口使用的 \(Y_j\)。

### 局部账本与阶段读取

`AuditBook` 为每个时间步分配一种扣费记录。`AuditBookMarks` 从初始空集合、登记批次不重复和逐步更新推出终态登记闭合。`AuditBookWire` 由前一张图中的末步输入和新加入的边还原完整路径。`AuditBookJoint.budget` 推出树查询、置换新边、外部登记和工作量扣费的总和至多 \(t\)。`AuditBookReplay.actual` 单独证明每张采样图都有扣费重放。它不保证独立重排出的顺序自动与树查询和工作量机器同步。

`PhaseDeskRates.dispatch` 在首次读取前按状态选择有类型的操作。`PhaseDeskProof` 核验普通读、工作量凭据和重读。后者复用首次读取时固定的测试。`PhaseVisit.Reads` 沿开口的实际路径给出访问和解码证据，`PhaseVisit.compile` 将其送入协议各阶段。换码时，五个不同键承担六项测试，旧抽样与旧批次抵消共享一个坐标。`PhaseBuildTurn.prefixes` 调用附录 A 的证明导出前缀界。`PhaseBuild.compile` 沿同一条尾路径组装阶段脚本，最终由 `ProtocolRun.paper` 合并。每次换码仍要给出冻结表、回复多项式、实际折叠步骤对应和合法性。

### 多次部分开口

`HeadFrozen` 从根登记前的日志按物理地址枚举全部可解码位置。`HeadFrozenRoot.inclusion` 在没有 `TreeFreeze.Bad` 时把通过认证的局部见证提升到完整冻结表。`OpeningRoot.common` 将这一步接到开口记录。

`BearAgreement.consistent` 同时要求每个被接受并认证的开口成功提取，以及下述条件下一致提取。两个开口属于同一张树、同一根，具有相同的 \(z,v\)，相同的已解析设置，树冻结无异常，且完整冻结表的锚点有效。此时允许两者看到不同的行子集。`BearAgreement.exact_event` 证明违反这组要求恰好等价于原失败事件，`BearAgreement.paper` 因而沿用原概率界。单个开口提取失败始终被计入。

`HeadFrozenFee.anchor` 对一张固定完整表和均匀新锚点给出锚点费用。上述多开口结论保留完整表锚点有效这一条件。尚未对任意自适应选根建立完整表锚点的统一计费，不能把该结论写成无条件的跨历史绑定定理。

## 尚需完成的协议实例化

1. 从一个统一的交错执行器导出 `AuditBookJoint.Evidence`。现有模型由有界树计划和自适应置换程序组成，尚未覆盖所有依赖中途置换回答选择下一次树操作的实现。
2. 从实际协议的消息处理程序导出 `ProtocolRun.Visited`。它检查成功解包、列表条件成立且接受的开口，要求每个阶段都由同一台机器上的访问支持。还需核对具体标签、费率、工作量记录、坐标解码与各轮合法回复。
3. 给出 `OpeningFile.Format` 的实际字节解包器，核对真实域基、取字游标、包装子边、地址位序及附加请求覆盖。现有证明采用有类型的开口数据。Rust 实现与这些数据的等价性尚未机检。

因此 Theorem 5.1 仍是有限模型中的条件证明。两个顶层入口均未使用占位证明或自定义公理。论文、Rust 代码与仓库可见性没有修改。

## 重放与审计

在解压目录使用 Python 3.11 或更新版本、Lean 4.36.0 及 `versions.json` 指定的已编译依赖。`PATH_TO_LAKE_PACKAGES` 是含 mathlib 等依赖的目录。

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part record --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

`theorem` 检查最新顶层结果及依赖。`record` 检查本版所有新增模块及依赖。`decode`、`opening`、`frozen`、`journal`、`visit` 分别用于设置解析、开口、完整冻结表、记录与计费、阶段访问。`revision8` 保留上一版终端入口。

本轮以已编译的 376 个旧模块和 mathlib 为依赖，在隔离目录分 44 和 5 个模块两批严格重编全部新增源码。`cold9.log` 和 `extra9.log` 提供源码摘要、逐模块结果与公理报告。又将新增模块联合导入，核对全部 209 条命名定理和引理。公理依赖均属于 `propext`、`Classical.choice`、`Quot.sound` 的子集。旧模块未全部冷重建。`theorems.tsv` 可查源文件和行号，`signatures.txt` 可查实际前提，`lean-check.log` 为累积记录，`SHA256SUMS` 用于检查归档。第八版设置证明详见 `history/Revision8.md`。下文保留早期工作，当前边界以文首为准。

## 第五版的有限流结论

设 \(1\le t\le 2^{128}\)，配置取自表 4 的九项。令 \(F\) 表示在同一次执行中，至少有一个已登记、认证通过且代数检查通过的打开，出现以下任一情况。

- 请求的认证叶与注册时冻结值不一致。
- 逆向提取未返回唯一的父矩阵，或从该矩阵读出的原生或打包求值与所报答案不一致。

在下述有限模型的条件下，Lean 给出

\[
 \Pr[F] < \frac{875000001}{1000000000}\,\frac{t}{2^{128}}.
\]

在 \(F\) 的补集上，任取两次打开，若它们对应同一个冻结根、相同解码规则及完整可见表、相同生成行、阈值、锚点和标量，则输出同一个矩阵。两次打开可以采用不同的地址枚举。这个同时成立的结论不需要再按打开对数乘一次概率。

| 层次 | 入口 | 已完成的连接 |
|---|---|---|
| §5.1 诚实执行 | HonestRun.completeness、HonestRows.tensor_complete | 任意合法轮次计划的批量增量、早读、端点、剩余权重和最终标量检查。另证八行收缩、七差分恢复 |
| B.1 逆向提取 | ReverseThree.three、ReverseEnd.terminal、ProtocolPath.reverse | 由终端公开向量逆推，逐轮保持同一支撑，恢复三次系数并撤销旧批量。路径只有终端和三折递归两种构造 |
| B.1 事件清单 | PathEvents.all、PathOpening.exactly | 列出锚点、投影、各次锁定、抽样、批量抵消、折叠及末端二次检验。证明清单与提取所排除事件等价 |
| 首表读出 | PathOpening.deterministic、HeadRisk.certified | 在列表、支撑和好事件前提下恢复唯一矩阵与原生或打包求值。一次两阶段首表实验的费用与重复尝试分开 |
| B.2 认证 | TreeFreeze.freeze、TreeCount.registered、TreeHistory.ordered | 用树查询首次出现的顺序还原冻结叶，按揭示前可见的目标集合计算总费用 |
| B.3 自适应工作量 | GateOrder.guessed、TapeFees.switchFee、FreshLedger.unknown_key | 首次读取、工作量匹配、猜测完整摘要与另一个独立坐标的联合费用。对固定其余坐标的单次费用证书取平均 |
| 有限流合并 | AdaptiveExtraction.ledger、AdaptiveExtraction.extract | 每个日志位置的失败谓词直接取该位置上全部打开对应的事件之并。由读前历史和局部费用构造日志，调用者无需另给全局失败包含关系 |
| 同根多次打开 | RootBinding.common、CausalBinding.no_extra_charge | 从同一日志与根定义冻结表，逐次验证可见表的完整枚举，用唯一性消去重复打开的额外计费 |
| B.5 预算 | WorkNumbers.checked、WorkNumbers.main、WorkNumbers.sharper | 内核核验九项配置。全区间推出 \(0.875020\)，在 \(2^{127}\) 处分两段得到上面的系数 |

### 第五版的检查与重放

新增模块逐个以警告视为错误的模式编译，再在同一文件中联合导入、对照每个声明的公理报告。此前已检查的依赖复用编译接口。预算分组另从空目录重建 7 个模块、59 条声明。公理报告只允许 `propext`、`Classical.choice`、`Quot.sound` 或其子集。源码、声明索引、签名和日志均在压缩包中。

九项为 Goldilocks 的 p79，以及 BabyBear、KoalaBear 各自的 Fast、Block、Swift、Dense16。已与论文归档内 `audit/b_audit.py` 的参数、费用计算片段核对。295 个有理数逐项约分后分子和分母完全相同。该比对独立于 Lean 的内核证明。

```text
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part budget --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part streams --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

三条命令依次重建预算分组、新增模块及其依赖、全包。检查环境和依赖版本见 README.md 与 versions.json。下文保留附录 A 和第 4 节的详细推导。

## 附录 A 与第 4 节

**附录 A 的有限换码实验已闭合。** 打开 `VerifiedAppendix.lean` 查看 `CST2.VerifiedAppendix.appendixA`。对清单里的参数，调用者无需提供方向概率、三折入口概率、初值小于 1 或五项条件失败率的证明。输入仍包括冻结表的联合单射和列表假设、方向的线性坐标同构、长度至多 \(L\) 的入口候选集，以及与清单相符的参数。均匀随机量由有限乘积空间给出，各次回复允许依赖此前揭示的量。

附录 A 完成时的存档含 103 个模块、465 条定理及辅助引理。这些源文件在本包中原样保留。

## 附录 A.2　每个变量占据一个最高次项

设 \(|E|=Q\)，\(H_\ell(z)=\sum_{i=0}^{R-1}z_i^{\ell+i+2}\)，\(0\le\ell<m\)。取 \(1\le r\le R\)，线性满射 \(A:E^m\to E^r\)，任意线性映射 \(B:E^R\to E^r\)，固定 \(b\in E^r\)。对均匀 \(z\) 有

\[
 \Pr[AH(z)+Bz=b]\le F_r:=\left(\frac{m+1}{Q}\right)^r
 \le Q^{-r}\prod_{t=1}^r(m+t).
\]

当 \(r=1\) 时两个表达式相等，\(r\ge2\) 时前者严格更小。约定 \(F_0=1\)。`Direction.sharp` 证明新界，`Direction.lemmaA2` 从中导出旧接口 `Eliminate.Direction`。

**主元。** 固定最后 \(R-r\) 个坐标，将其贡献移到右边。对 \(A\) 的行取线性组合，选出互异的最右主元 \(p_0>\cdots>p_{r-1}\)。第 \(j\) 行里，变量 \(x_i=z_i\) 的最高指数为 \(p_j+i+2\)。按主元降序排列保证 \(d_j=p_j+j+2\le m+1\)。

**权重。** 对 \(1\le t<r\) 选取

\[
 N_t=2(p_t+t+1)+1,\qquad \frac{w_t}{w_{t-1}}=\frac{N_t}{N_t+2}.
\]

清除分母得到正整数权重。令 \(L_i(X)=(X+i+2)w_i\)，则相邻两式之差与 \(2(p_t-X)+1\) 同号。在 \(X=p_j\) 处序列先严格上升至 \(j\)，再严格下降。故第 \(j\) 行唯一最高权重项是非零倍的 \(x_j^{d_j}\)。每个变量的一次项都低于它自己的最高幂，故允许任意仿射扰动。全部权重比较在整数上进行，域的特征不受限制。

**解数。** 在任意有限解集 \(S\) 上，用第 \(j\) 行将 \(x_j^{d_j}\) 表成较低权重项。按总权重归纳，所有单项式的取值都由 \(0\le\alpha_j<d_j\) 的单项式张成。对 \(u\in S\)，为每个 \(v\ne u\) 选一个不同的坐标 \(i(v)\)，将 \((x_{i(v)}-v_{i(v)})/(u_{i(v)}-v_{i(v)})\) 连乘即得 \(u\) 的指示函数。因而

\[
 |S|=\dim E^S\le\prod_j d_j\le(m+1)^r.
\]

除以 \(Q^r\) 并对固定坐标平均即得结论。该证明完全避开代数闭包、射影曲线与仿射 Bézout。例子 \(m=7,\ p=(6,4,1)\) 可取 \(w=(165,143,117)\)，得 \(8\cdot7\cdot5=280\)，统一新界为 \(512\)，旧界为 \(720\)。

| 证明环节 | Lean 入口 |
|---|---|
| 选取最右主元、构造统一权重 | `DirectionPivots.ordered_pivots`、`DirectionWeights.weights` |
| 按权重归纳、插值与维数界 | `DirectionSpan.lean`、`DirectionBox.lean`、`Direction.product` |
| 固定种子后缀再平均 | `DirectionSlices.lean`、`Direction.sharp` |
| 消去旧 A.2 参数与接入新界 | `EntryClosed.original`、`EntryClosed.entry`、`EntryClosed.on_tape` |
| 三折入口、初值和旧证书的单调性 | `DirectionCompare.budget_le`、`DirectionCompare.initial_le`、`DirectionCompare.transfer` |

## 附录 A.3　一个回复能解释多少例外挑战

`AppendixA3.appendixA3` 保留原参数化接口，`EntryClosed.original` 用已证明的 A.2 将其闭合。`EntryClosed.entry` 在相同事件上直接给出下文的新 \(F_r\) 界。

**冻结数据和实验。** 输入三折的线性码、可见叶掩码、两个半表、仿射权重和主张、方向坐标的线性同构。要求 \(Z<T\le n\)，任意超过 \(Z\) 个叶子联合单射，任意双中心上的父消息对列表至多 \(L\)。沿对角嵌入 \(y\mapsto(y,y)\) 即得单行列表界。具体协议取 \(m=8k\)，三折公用同一 \(z\)，\(R=27\) 或 \(34\)。`AffineBatch.propagate` 证明固定线性投影后，重复抽样及共享种子的批量更新仍可写为常量加线性项。实际编码证书、具体协议数据到这些输入的实例化仍需独立核对。

| 环节 | 关键 Lean 声明 | 结论 |
|---|---|---|
| 单一回复 | `ReplyModel.common`、`Fit.full`、`Eliminate.eliminate` | 首折扣除 \(r\nu\) 后除以 \(r(1-r)\)，其余两折允许任意二次多项式。商去自由列后得到 \((j-a)_+\) 条满行秩方向约束，\(a=4,3,3\)。 |
| 见证下界 | `Witness.representatives`、`Witness.lower` | 同一挑战只选一个点。用最小满足阈值的增广维数 \(j\) 贪心选点，得到至少 \(D_j=\prod_{v<j}(S_j-S_v)\) 个有序独立见证。 |
| 见证上界 | `Exceptional.Data.hull_bound`、`Witness.upper` | 结合 A.1、普通基位置、基向量及张成空间内的候选数得到 \(N_j\)。端点 \(j=J\) 直接枚举。 |
| 概率 | `WitnessMass.bound`、`SingleReply.normalized`、`ReplyEvent.slice` | 每个种子、见证对只计一次。允许回复随种子选择，同一见证上的回复必须一致。 |
| 从切片到入口 | `Canonical.entry`、`AppendixA3.appendixA3` | 先前端点使后续事件失效。在 \(E^R\times B\times E\times E\) 上按其余随机量平均。\(B\) 包含旧表抽样与其余批量随机量。 |
| 局部恢复 | `FoldRecovery.recover` | 在 \(E_i\) 外固定合法回复后，先确定一个坏挑战集，再同时对所有匹配消息恢复同一支撑、父多项式、端点和与首折三次系数。 |

取 \(c=(n-Z)/(T-Z)\)，\(J=R+a\)。\(E_i\) 表示存在一个合法回复，在至少 \(S_J\) 个**互异挑战**上解释例外点。对 \(j<J\)，

\[
 N_j=\sum_{\substack{2\le d\le j\\S_j\le C_dc^{(j-d-1)_+}}}
 \binom jd(QL)^d(Lnc^{d-2})^{j-d},\qquad N_J=(QL)^J .
\]

原稿取 \(C_d=(n+1)d\)，加强版取 \(C_d=\max\{n+d,cd\}\)。`RankCutoff.p_le` 证明加强筛选对任意合法参数都不会增大上界。两者都得到

\[
 \Pr(E_i)\le p_i=\sum_{j=2}^{J}\frac{N_jF_{(j-a)_+}}{D_j},
 \qquad b'_i=\frac{S_J+2+Ld_i}{Q},\quad(d_1,d_2,d_3)=(4,2,2).
\]

## 附录 A.1　通过坐标函数控制双秩

设 \(B'\) 个例外点的挑战互异，\(d=\mathrm{rank}(v)\)，\(j=\mathrm{rank}(v,rv)\)，其中 \(v=(1,r,y)\)。假设 \(Z<T\le n\)，任意超过 \(Z\) 个叶子的线性映射联合单射。每点在相同缺失掩码下匹配至少 \(T\) 个叶子，且无法在其全部匹配叶上提升为同一对父消息。记 \(c=(n-Z)/(T-Z)\)。

`CST2.TwoRanks.lemmaA1` 直接给出论文两条原界。`CST2.TwoRanks.sharpened` 进一步证明

\[
 B'\le nc^{d-2},\qquad
 B'\le \max\{n+d,cd\}\,c^{(j-d-1)_+}.
\]

因 \(d\ge2\) 且 \(1\le c\le n\)，加强后第二式的前因子至多是原稿的 \((n+1)d\)。

**证明关键。** 在当前点集 \(S\) 上，令 \(W_S\) 为 \(1,r\) 和全部 \(\ell(y)\) 张成的函数空间，令 \(g_S=\dim(W_S+rW_S)-\dim W_S\)。满集上 \(\dim W=d,\ g=j-d\)。限制到一个叶子的命中集合 \(H\) 时，两空间及其商都满射到相应限制空间，故两种维数都不增。

若 \(g_H=g_S\)，商映射是单射。于是凡 \(f\in W_S\) 在 \(H\) 上为零，\(rf\) 仍属于 \(W_S\) 且在 \(H\) 上为零。对某点 \(x\) 有 \(f(x)\ne0\) 时，逐次乘以所有 \(r-r(z)\)、\(z\ne x\)，可归一化得到 \(x\) 的单点指示函数。这样的孤立点至多 \(d\) 个。

- \(g_S=0\) 时可从常数 1 得到所有单点函数，故 \(|S|\le d\)。
- \(g_S>0\) 时，每个保留增量的叶子都命中非孤立部分的全部点。若有超过 \(Z\) 个这样的叶子，剩余点上的消息均为仿射函数，例外性迫使其点数至多为 \(n\)。加回孤立点，总数至多 \(n+d\)。
- 否则能保留至少 \(1/c\) 的点并严格降低增量。正增量终止的代价至多为 \((n+d)c^{g-1}\)，零增量终止的代价至多为 \(dc^g\)。

这一证明只用有限维线性代数和有限计数。论文原稿中的有理函数域矩阵束与余子式证明没有逐行形式化。英文补篇源文件为 `CST2_Appendix_A.tex`。

## 附录 A.4　自适应前缀

`CST2.Adaptive.appendixA4` 在有限均匀样本空间上分别揭示 \(z\)、旧表抽样和批量随机数、\(r_1\)、\(r_2\)。每个前缀的平均按实际完整样本计数，允许不同前缀有不同数量的后续样本。每个 \(E_i\) 只使用前 \(i+1\) 组变量，因而可在对应时刻判定。

\[
 V_u=\sum_{\substack{1\le i\le3\\u\le i+1}}
 \frac{\Pr(E_i\mid\mathcal F_u)}
      {\prod_{\ell=u+1}^{i+1}\delta_\ell},\qquad
 (\delta_1,\delta_2,\delta_3,\delta_4)=2^{-129}(11/16,32,9/16,9/16).
\]

机检涵盖以下内容。

- 初值上界、同一历史上 \(V_u\) 取值相同、逐项条件期望的塔性质，以及 \(\mathbb E[V_{u+1}\mid\mathcal F_u]\le\delta_{u+1}V_u\)。
- 若 \(V_u<1\)，下一步达到或超过 1 的条件概率至多为 \(\delta_{u+1}\)。每个 \(E_i\) 都迫使最迟在 \(i+1\) 时发生首次越界。
- `CST2.Charges.five` 给出 \(\sigma_{\rm in}+\delta_1,\ e_{\rm old}+28/Q+\delta_2,\ b'_1+\delta_3,\ b'_2+\delta_4,\ b'_3\)。最后一项不另计越界费用。

**接上五项费用。** `CubicLock.bound` 把三次系数碰撞化为一条非零方向约束，再按无序对计数。`OldSample.lean` 和 `Batch28.sampled` 分开处理有放回抽样、独立系数与共享种子幂次。`FoldRule.rule` 使用合法回复和 `FoldRecovery.recover` 对应的坏挑战集。`FiveKeys.five` 把各项界放回同一乘积实验，末次挑战在第四段历史处仍未揭示。`AppendixA.closed` 给出一般参数的合并定理，其中数值条件是 \(V_0<1\)。

## 有限参数的内核证明

`CertCheck.profiles` 列出 37 组去重参数，覆盖 52 个域、配置和尾表组合。`CertCheck.checked` 用 `decide +kernel` 逐项核验整数不等式。原筛选包含加强筛选，只需核查一遍 27,546 个中间项与 111 个端点。`CertSound.initial` 将结果送回有理数见证和。对 \(i=1,2,3\) 令 \(P_i=2^{129(i+1)}\)。乘上 \(P_i\) 后，每个中间项至多 \(1/8192\)，端点至多 \(13/8\)。由于 \(J\le38\)，

\[
 P_i p_i\le 13/8+38^2/8192\le15/8,\qquad
 P_i\prod_{\ell=1}^{i+1}\delta_\ell\in\{22,99/8,891/128\}.
\]

三个乘积都至少为 6，所以初值每项至多 \(5/16\)，合计 \(V_0\le15/16<1\)。`VerifiedAppendix.appendixA` 将这个证明代入一般定理。对清单以外的新参数，仍可使用 `AppendixA.closed` 并提供相应初值证明。

**单独的精确计算。** 下表固定加强后的秩筛选，只替换方向因子。每项显示值从有理数向上舍入到 14 位有效数字。两套筛选、两种方向因子和三折入口的完整对照见 `direction.csv`。

| 第三张尾表，\(k=64\) | 原乘积界给出的 \(V_0\) 上界 | 新幂次界给出的 \(V_0\) 上界 |
|---|---:|---:|
| Goldilocks p79 | 0.43018481762432 | 0.21953040966741 |
| BabyBear Fast | 0.0096087243606397 | 0.0049034903772025 |
| KoalaBear Fast | 0.026660622365850 | 0.013605354916485 |

在全部 52 行中，最高上界下降约 49%。`check_fit.py` 和 `check_direction.py` 分别与 Lean 的 `#eval` 比对 222 个约分后的有理数，444 项完全相等。这些小数与比对结果独立于内核对 \(V_0<1\) 的证明。协议、查询次数和证明实现均未改变。

## 复现

使用 Lean 4.36.0、Python 3.12 与 `versions.json` 指定的九个依赖仓库。将 `PATH_TO_LAKE_PACKAGES` 指向已编译的依赖目录。第一条命令重建方向界及相关抽样引理，第二条覆盖附录 A 全部依赖并比对两套有理数。省略分组选项会重建全部模块。

```text
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part direction
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part appendix --compare
python -B check_direction.py
```

`lean-check.log` 记录各阶段编译与公理检查，`a2-replay.log` 记录独立重建的 14 个模块。`signatures.txt` 收录定理类型，`theorems.tsv` 给出逐条依赖。`CST2_Appendix_A.tex` 是英文补篇，`A2_replacement.tex` 可直接替换原稿中 Lemma A.2 的证明，保留原稿后文的 \(F_r\) 定义。

---

# 第 4 节机检记录

**三个目标均已在有限均匀抽样模型中证明。** Theorem 4.4 给出早读的最低次数及构造。Lemma 4.2 从可见列的标量列表界导出好锚点。Corollary 4.3 给出实际投影失败事件的概率界、精确支撑提升和跨打开唯一性。`adaptive_anchor` 还把后两步合成一次允许声明依赖锚点的实验。

| 论文结论 | Lean 入口 | 调用者需要提供 |
|---|---|---|
| Theorem 4.4 | `CST2.Early.theorem44`、`separating_iff` | 有限域、非空等长两半、固定线性读出。低次分支量化任意合法且满足权重不变性的修正项 |
| 论文使用的短种子 | `CST2.Early.third_seeded`、`seeded_list` | 预先固定的不同消息对或候选列表，\(R\ge1\) 且整个种子向量在 \(E^R\) 上均匀抽取 |
| Lemma 4.2 | `CST2.Head.lemma42`、`exists_anchor` | 冻结表、标量列表证书、可见列数与名义长度约束。存在性另需数值界严格小于 1 |
| Corollary 4.3 | `CST2.Head.corollary43`、`lift_all` | 三次扩域的大小关系、好锚点、投影前固定的声明及独立的锚点系数 |
| 跨打开唯一性 | `CST2.Head.unique_openings` | 同一表、同一锚点、同一标量，两次检查都通过且均在对应坏事件之外 |
| 联合界及具体实例 | `CST2.Head.adaptive_anchor`、`certified_head` | 可依赖锚点的声明函数。允许的参数满足 `Profiles.Fits` 时可直接代入首表常数 |

## 1　四次早读

设消息长 \(M=2d\)，\(d>0\)。取任意端点为零且对所有输入都满足次数限制的修正多项式 \(J\)。权重更新产生的乘积张成 \(1,t,t^2\)，故不变线性读出必须消去它们。令 \(g^0\) 表示权重为零的回复，则

\[
t\,g^0_{(u,u)}(t)=g^0_{(0,u)}(t).
\]

右端次数至多 \(D\)，所以左端中 \(g^0_{(u,u)}\) 的第 \(D\) 次系数为零。这给出 \(D\le3\) 的盲视结论，也排除了四次时只读最高项的方案。该论证无需预设 \(J\) 的标准形。

当 \(D=4\) 时，在次数至多四的子空间上，可分离读出恰为
\[
 A[t^3]+B[t^4],\qquad A\ne 0.
\]
对应的两行变换行列式为 \(-A^2\)。`Switch.lean` 给出五项系数和权重不变性，`Degree.lean` 处理任意合法修正项，`Readout.lean` 证明全向量变换的单射性。

**两项概率保证依赖不同的分布。** 全独立方向给出每对至多 \(1/Q\)。论文的短种子构造以 \(R\ge1\) 个域元素生成 \(H_\ell(z)=\sum_{i=0}^{R-1}z_i^{\ell+i+2}\)。固定其余坐标后，\(z_0\) 仍条件均匀。非零差向量给出的多项式次数至多 \(M+1\)。由此得到每对至多 \((M+1)/Q\)，固定列表 \(S\) 至多 \(\binom{|S|}{2}(M+1)/Q\)。短种子的单对上界仅在 \(M+1<Q\) 时严格小于 1。权重可依赖种子和候选消息，候选列表须先固定。`separating_iff` 证明定性分离与存在强分布等价，允许更换分布。

## 2　同时控制所有响应的单锚点

记 \(q=|F|\)、\(Q=|E|\)、\(c=q-(n-T)>0\)、\(\sigma=c/q\)、\(J=\lfloor qL/c\rfloor\)、\(A=q^2L/c\)。\(n\) 为名义长度，可见列数可以更小。论文取 \(0<T\le n\)，从而 Lean 自然数减法与这里的整数减法一致。列表假设 `ListBound` 要求每个标量接收词至多有 \(L<q\) 个消息命中至少 \(T\) 列。若已知完整码表证书，可用 `list_restrict` 限制到可见列。

`Valid` 同时要求父矩阵锚点值两两不同，且对任意响应点，通过该点的像线方向少于 \(m\) 个。对 \(m>n\ge1\)，已证
\[
 \Pr[\neg\mathrm{Valid}]
 \le \frac{(a+b)\binom J2}{Q}
   +\frac{b A^3}{Qm(m-1)(m-n)}.
\]

- `Tensor.lean` 递归定义高位在前的 \(\chi\)，计数非零多线性形式的零点。`Anchor.lean` 对父矩阵的无序对求并界。
- `Residual.lean` 与 `RecordGeometry.lean` 从真实秩一记录提取非零残差。不同方向需要不同列，故每个原矩阵点至多承载 \(n\) 个方向。这个界直接在扩域矩阵空间成立。
- `Geometry.lean` 将没有共同原矩阵的三线并发转化成非零多线性约束。`Incidence.lean` 证明一旦某点出现至少 \(m\) 个方向，至少产生 \(m(m-1)(m-n)\) 个新有序三元组。`Small.lean` 处理 \(n<2\) 的计数边界。
- `Lemma42.lean` 代入真实的父矩阵数和记录数，并保留 \(J\) 的向下取整。`exists_anchor` 在上式右端小于 1 时给出存在性。无需额外传入方向覆盖或并发数假设。

## 3　从实际失败事件到投影界

给定好锚点和 \(Q=q^3\)，在所有投影向量 \(\pi\) 和独立批量系数 \(\lambda\) 上均匀计数。声明用固定的有限集合索引，锚点对应的系数始终独立均匀。可将一个非锚点系数固定为 1，或用 `emptyQuery` 表示全部系数都随机。`Coordinates.query` 对任意权重向量与声明值构造具体查询。

`Failure` 对抽样后的候选消息取存在量词。它要求有消息命中至少 \(T\) 个位置并通过批量检查，却找不到在同一精确支撑上满足全部声明的父矩阵。`Lift.cover` 证明此事件包含于下列四类事件的并集。

| 来源 | 计入上界 |
|---|---:|
| 零维支撑对应的父矩阵给出错误声明 | \(2J/Q\) |
| 秩一记录的像线经过锚点响应，按方向计费 | \(m/Q\) |
| 秩一记录的像线偏离锚点响应，按记录计费 | \(2A/Q^2\) |
| 残差维数至少为二 | \(L/(\sigma q^4)\) |

因此
\[
 \varepsilon_{\rm proj}=\frac{2J+m}{Q}+\frac{L}{\sigma q^4}+\frac{2A}{Q^2}.
\]

`Sampling.lean` 通过双射将抽象线性泛函换成真实均匀坐标。`lift_all` 在坏集外同时提升所有通过的消息。`unique_openings` 允许两次打开使用不同声明、投影、批量系数和候选消息。相同的冻结表、锚点和标量使它们归于唯一共同父矩阵。本版的 TreeFreeze 在有序树日志中证明已认证位置与冻结表一致。

## 4　双 Bear 域的首表数值

`adaptive_anchor` 对固定表先抽锚点，再由锚点确定声明，最后抽取独立的投影和批量系数。一次实验中，锚点无效或发生投影失败的概率至多 \(\varepsilon_{\rm anc}+\varepsilon_{\rm proj}\)。此处直接相加，不要求两个坏事件独立。

下表给出联合上界乘 \(2^{128}\) 的结果，全部向上取至小数点后九位。取 \(q=p^2,\ Q=p^6,\ m=7\cdot2^{53}\)。表中参数来自修订稿 `audit/anchor_audit.py` 的八组打包配置。

| 首表 | \(n\) | \(T\) | \(L\) | BabyBear | KoalaBear |
|---|---:|---:|---:|---:|---:|
| Fast | 262144 | 92714 | 2530 | 0.651979627 | 0.559073667 |
| Block | 262144 | 98424 | 2455 | 0.623511893 | 0.530605933 |
| Swift | 65536 | 35714 | 2530 | 0.629994064 | 0.537088105 |
| Dense16 | 65536 | 32318 | 2530 | 0.629994064 | 0.537088105 |

`Profiles.lean` 用 `decide +kernel` 验证八组整数不等式。`HeadBound.lean` 将同一谓词应用于联合事件，得到
\[
 1000\cdot 2^{128}\,|\mathrm{Bad}|\le652\,|\Omega|.
\]
参数核对使用 `check_profiles.py` 和独立有理数计算，逐项结果见 `profiles.csv`。这里输入的 \(L\) 和域大小关系仍需各自的数学证书。

## 5　复核与声明边界

此前的第 4 节独立分组共 31 个 Lean 模块、162 条定理声明。原始 `Projection.lean` 的 24 条和前一版其余 27 条均保留，新增 111 条，计数包含辅助引理。`verify.py` 在空临时目录中按依赖编译，警告视为错误，并检查每条声明的公理报告。允许的标准公理为 `propext`、`Classical.choice`、`Quot.sound`。可在 `signatures.txt` 直接查阅主定理的量词和假设，在 `theorems.tsv` 查阅逐条公理与源码行号。重放命令与依赖版本见 `README.md` 和 `versions.json`。

第 4 节部分覆盖三个指定结论以及一次首表联合实验。**Theorem 5.1 的完整非交互安全归约仍未机检。** 第九版的完整边界见文首。论文 PDF 和原论文归档未改动。
