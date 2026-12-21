# Column Switch 的 Lean 证明与复核记录

CST2　匿名私稿　第十一版　2026 年 12 月 20 日

**双 Bear 三表协议已有一个从原始开口出发的 `FlowCertified.Writes` 实例。** `IssueConcrete.writes` 证明一份事先给定的候选开口在完成回放时满足写入条件。构造器实际读取设置、挑战和工作量摘要，并检查候选开口中的 22 个声明值。结论不再要求调用方提交写入证明、逐步执行记录或最终凭据覆盖证明。

**适用范围是一次固定候选开口的回放。** 本版把开口、设置值、三张闸门凭证及各行采样器固定在执行之前。尚未把根据随机回答在线选择开口、跨多次尝试复用键的一般程序归约到这个实例。固定实例的概率界不能直接推广为论文 Theorem 5.1 对任意交错执行的完整证明。

新增 35 个 Lean 模块、143 条命名定理与引理。合计 510 个模块、2341 条。第十版的 475 个 Lean 源文件逐字保留。下文省略 `CST2.` 前缀。

## 先看三个入口

| 定理 | 可以直接核对的结论 |
|---|---|
| `IssueConcrete.writes` | 由对应协议的回放程序、局部代数条件和各行采样参数，导出第十版的 `FlowCertified.Writes` |
| `IssueConcrete.output_iff` | 有限带上实际返回单槽文件，当且仅当时钟至少 29 步、非树额度够付所有调用、每一行都与实际读数相符 |
| `IssueEvent.bound` | 直接对固定原始开口的失败事件给出界。定理签名中没有 `Writes`、`Ready`、`Covered`、供给不变量或逐执行账本 |

`IssueEvent.exact_event` 将原有的 `OpeningEvent.event` 展开到唯一的候选开口。最终文件非空、图中设置解析为声明值、首表可见行及全部附加请求认证与解码通过、开口被接受、提取条件失败，这些条件合取恰好得到原事件。认证仍作用于原来的树、根、叶子、地址和原始代数输入。擦除凭据时不修改任何内容。

对指定的 Swift 或 Dense16 配置、\(p\in\{2013265921,2130706433\}\)、\(1\le t\le2^{128}\)、树读取及登记配额 \(a+b\le t\)，在下列局部条件下，

\[
 \Pr_{\mathrm{perm}}[\text{固定开口回放失败事件}]
 < \frac{875020}{1000000}\frac{t}{2^{128}}.
\]

`IssueConcrete.paper` 与 `IssueConcrete.agreement` 同时保留第十版的通用事件和有条件的一致性表述。当前只有一个候选位置，后者本身不提供对两份独立自适应开口的额外结论。

## 29 条指令从哪里来

实例采用打包后的 \(5+14\) 维开口。两次换码各有一个种子向量、一个旧表联合抽样和三个标量折叠挑战。终端包含抽样、批处理和八轮二次折叠。对于 \(d\) 次换码、\(k\) 轮终端折叠，`IssueRaw.count` 从实际路径推出 \(2+5d+2+k\) 个协议读数。

| 零起算的读数位置 | 声明 | 读数个数 | 额外调用 |
|---|---|---:|---:|
| 设置 | 用给定的域编号解出并核对设置值 | 0 | 1 |
| 0、1 | 单锚点、投影 | 2 | 0 |
| 2 至 6 | 第一次换码，位置 3 为旧表联合抽样 | 5 | 2 |
| 7 至 11 | 第二次换码，位置 8 为旧表联合抽样 | 5 | 2 |
| 12、13 | 终端抽样和批处理，位置 12 经过闸门 | 2 | 2 |
| 14 至 21 | 依次更新两条向量的二次折叠 | 8 | 0 |
| 合计 | 22 个读数、3 次挑战、3 次工作量查询、1 次设置读取 | 22 | 7 |

每个带闸门的读数先核对 256 位挑战，再用声明的 nonce 查询工作量摘要，核对完整摘要后才读取对应的闸后键。三张凭证的低 64 位须通过对应阈值。普通行、设置行、闸门行、工作量行和闸后行的地址由位置决定。`IssueSchedule.unique` 在三组工作量输入互异的前提下证明全部 29 个地址不重复。`IssueColors.nodup` 和 `IssueColors.length` 由 Lean 内核直接计算。

**29 是控制器指令数。** 一条帧读取的费用是填充块数加挤出次数，一条工作量查询的费用是 1。设 \(C\) 为 29 条指令的费用之和，\(w\) 为实际有限带，则

\[
 \mathsf{file}(w)=[()]\quad\Longleftrightarrow\quad
 29\le t\ \land\ C\le t-a-b\ \land\
 \forall c\in\mathsf{lines},\ \mathsf{Good}(c,w_{\mathsf{key}(c)}).
\]

读数不符、拒绝采样未完成、时钟或经费耗尽均不能使游标越过尚未完成的行。`IssueLiveWitness.exists_success` 进一步证明，键互异时，只要预算足够且每行各自存在可行回答，就存在一条使回放写出的共同有限带。这个结论未假定所有原始开口或所有采样器都存在这种回答，也未声称实际 Rust 字节串都能回放。

### 配置与计费

| 参数 | Swift | Dense16 |
|---|---|---|
| 三张表的长度 | 65536、32768、8192 | 65536、32768、8192 |
| 消息维数 | 16384、2048、256 | 16384、2048、256 |
| 协议阈值 | 35714、8932、1580 | 32318、7800、1362 |
| 抽样次数 | 134、62、51 | 115、57、47 |
| 两次换码的种子个数 | 34、34 | 34、34 |

三张表的工作量阈值依次为 `7611029118408539`、`3948581153541897`、`60930215699414710`。本版适用这两个三表配置。四表 Fast 不在此实例内。上述表长、种子数、抽样次数、阈值和整体阶段顺序与本地三表 Rust 版本作了源码对照，没有执行 Rust 基准测试或字节级一致性证明。

`IssueRates.prices` 对真实路径递归，每次换码只给第二个坐标使用旧表费率，终端抽样使用末表费率，其他位置使用普通费率。`IssuePrice.schedule` 再把这条序列与由 22 个实际键产生的费用逐项对齐。`IssueAuto.table` 据此生成每个读取指令所需的 `PhaseRule.Primitive` 证明。终端仅需普通轮形状和次数至多二，未把终端接受当作实例前提。

## 写入证明的构造

1. `IssueRaw.tests` 从候选开口读出测试谓词与声明值。每个换码组的五个位置由同一张挑战带中的投影指定。终端的下一轮输入使用本轮实际挑战折叠得到。
2. `IssueRun.run` 在程序计数器上归纳。每个已完成位置具有真实的首次查询状态与回答，计费记录不会因进入下一步而丢失。`IssueProof.paid` 将成功比较转成该条指令的解码凭据，闸后读取还需 `IssueGate.authorize` 核对父记录。
3. `IssueRaw.reconstruct` 使用首表、换码和终端凭据重建带证明的开口，并证明擦除后等于输入的整份原始开口，包含认证档案与附加请求。`IssueWrites.writes` 由此证明每个可达写入点的局部义务。
4. `IssueRaw.format` 只返回一个指向固定候选对象的单位标记。该标记在声明的设置上解出原对象，在其他设置上解码失败。这种建模避免把高宇宙层级的数学对象放进小类型的执行文件，但还没有实现 Rust 的序列化格式。

## 尚未消除的假设

- `IssuePrice.Local` 要求首表尺寸、域大小与费率匹配，所选行满足列表界与基数条件，声明锚点有效，星号查询一致。两次换码各自需要合法的代数模型与阶段匹配，末表维度、域阶、八轮形状和次数要正确。锚点不良的分支尚未由这个实例统一覆盖。
- `IssuePrice.codecs` 提供各行的有限字采样器、默认值及帧长界。协议读数按每块 42 个小端 32 位字处理，设置单独使用相应的 Swift 或 Dense16 编号。具体标签、公开设置键、域基、nonce、三个通过阈值的摘要，以及三组互异的工作量输入均需与目标程序一致。
- 树计划、子边算法和叶子解码仍是参数。回放核对的是预先固定的候选数据。真实实现中的可变转录状态、重试搜索、交错树操作、未完成或不良锚点分支、多个候选开口及共享键仍需独立的细化证明。

下一步优先让第一次挑战决定后续消息和帧标签，再证明每次可能的输出都由其实际前缀支持。该扩展必须保留失败分支，不能只对最终被接受的记录补证。

## 重放

使用 Python 3.11 或更新版本、Lean 4.36.0 和 `versions.json` 锁定的已编译依赖。将 `PATH_TO_LAKE_PACKAGES` 换为包含 mathlib 的依赖目录。

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part writes --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

`writes` 检查本版新增模块及其依赖。`claim` 检查原始开口重建，`cursor` 检查控制器和查询顺序，`revision10` 保留上版顶层选择。小内存机器可以加 `--jobs 2 --threads 1`。

本轮分 22、12、1 个模块三批隔离重编全部新增源码，使用前版已编译依赖及本轮先前已检查的模块，并将本版新增模块联合导入。此前 475 个模块未全部从零重编。公理依赖均属于 `propext`、`Classical.choice`、`Quot.sound` 的子集。可查 `cold11.log`、`extra11.log`、`event11.log`、`signatures.txt`、`theorems.tsv`、`lean-check.log` 与 `SHA256SUMS`。第十版说明位于 `history/Revision10.md`。下文保留早期证明，当前边界以文首为准。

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

第 4 节部分覆盖三个指定结论以及一次首表联合实验。**Theorem 5.1 的完整非交互安全归约仍未机检。** 第十一版的完整边界见文首。论文 PDF 和原论文归档未改动。
