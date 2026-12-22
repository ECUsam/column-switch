# 怎样核对 Lean 中的定理 5.2

> **本研究主要由 AI 生成。** 具体使用范围见[论文第 21 页](../paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)。

[English](REVIEW.md) · [论文定理 5.2](../paper/tex/Column_Switch_Revised.tex#L839-L853) · [附录 D.3](../paper/Column_Switch_Hybrid_Rev3_D3.pdf) · [附录 H.1 接口表](../paper/tex/Column_Switch_Revised.tex#L3620-L3657) · [编译说明](README.md#reproduction)

**同一个承诺在两个不同的点上开封，验证都通过，提取器一定会返回同一张矩阵吗？** 只要没有发生定理中的失败事件，答案就是肯定的。核对时先找 `correct` 的唯一性条件，再看两次开封是否共用同一个见证集合。

## 1. 定理对哪些执行成立？

在访问预言机前固定 Hybrid 配置、所用的域（BabyBear 或 KoalaBear）及 [公共种子](../paper/tex/hybrid.tex#L10-L16)。在经典实验中，认证和工作量检查共用一个理想压缩函数，另有一个独立的理想置换，允许正向和逆向查询。[工作量上限](../paper/tex/Column_Switch_Revised.tex#L817-L823) 对每条执行路径分别生效，验证也要计费。

对每个整数 $1 \le t \le 2^{128}$，只要类型化执行满足第 3 节的前提，Lean 就给出以下严格上界。

$$
\Pr[\mathrm{Result.bad}] < \frac{843751}{10^6}\,\frac{t}{2^{128}}.
$$

上界已计入公共参数生成失败的概率。[分母 `WorkBudget.K`](v17/WorkBudget.lean#L15) 是常数 $2^{128}$。[域配置](v17/DualRegister.lean#L25-L36) 里的 `K` 指扩域。两处符号容易混淆。

| 公共参数如何计费 | Lean 打印的完整命题 | 结论约束的概率 |
|---|---|---|
| 生成成本全部计入 $t$ | [`V17Frozen.paper`](v17/audit/signatures17.txt#L1416-L1433) | 置换程序中的 [`PermBridge.mass`](v17/PermBridge.lean#L19-L26) |
| 提取器可以按需重放公共参数生成过程 | [`V17Frozen.indexed`](v17/audit/signatures17.txt#L1434-L1449) | 给定执行树按实际转移律运行时的 [`realProb`](v17/OnlineLoss.lean#L44-L54) |

先读 [第 22–36 行](v17/V17Frozen.lean#L22-L36)，再读 [两条定理](v17/V17Frozen.lean#L38-L59)。`include counts f origin` 把三个前提同时带入两条定理。上表的完整命题已经把它们展开。

## 2. 什么算提取失败？

把 [论文中的失败事件](../paper/tex/Column_Switch_Revised.tex#L799-L815) 与 [`Result.bad`](v17/DualDocket.lean#L70-L74) 对照。展开一层后，[整个批次只用一个存在量词](v17/DualDocket.lean#L50-L53)。

```lean
def Batch.bad := ∃ e ∈ b.entries, Checks e.item ∧ ¬ e.item.success
```

[解码时](v17/V16Parse.lean#L23-L29) 每条类型化提交都保留一项记录。[`Checks`](v17/DualPacket.lean#L61-L70) 核对声明、端点方程、终端算术、工作量回执、抽样结果和三张表的认证路径。只要其中一条通过检查却未能正确提取，整个批次就发生失败。定理使用 `bad`。下一行的 `orderedBad` 额外要求符合查询顺序。

[`Item.success`](v17/DualPacket.lean#L74-L88) 调用 [`ReverseChain.correct`](v17/ReverseChain.lean#L45-L47)，把成功拆成四个同时成立的条件。

```lean
∃ m, out = some m ∧ W m ∧ (∀ z, W z → z = m) ∧ read m = answer
```

| 条件 | 核对方法 |
|---|---|
| `out = some m` | [提取器](v17/DualPacket.lean#L74-L81) 要能还原查询键、逆推两次换表并返回矩阵。返回 `none` 就不满足这一项。 |
| `W m` | [`Root.W`](v17/DualHead.lean#L71-L72) 要求至少有 [30,920 个可见列](v17/DualRegister.lean#L49-L59) 与编码相符，且两个锚点求值都与承诺一致。 |
| `∀ z, W z → z = m` | 所有满足条件的矩阵都必须等于 `m`。即使求值正确，只要还有第二个合法见证，这一项就失败。 |
| `read m = answer` | [`Item.read`](v17/DualPacket.lean#L83-L88) 对解包后的消息在本次开封点求值，结果必须等于声称值。 |

**回到两次开封。** 在同一次执行里，登记时冻结的首表、锚点抽样结果和承诺中的两个标量共同确定了 `W`。两次开封可以有不同的求值点，但它们共用同一个 `W`。上表第三项保证两次提取的矩阵相同，第四项保证它能解释两个声称值。这正是 [`repeated`](v17/DualPacket.lean#L106-L109) 的结论。

## 3. 具体执行还必须满足什么？

下表按含义归纳两条定理的共同前提。有些条件写在输入类型内部，完整量词见第 1 节的两份签名。

| 共同输入 | 必须满足的条件 |
|---|---|
| [随机带与公共参数](v17/V17Frozen.lean#L22-L31) | `E` 给出有限随机带与所有回答坐标的乘积之间的双射。[`Blocks`](v17/V16RankComplete.lean#L17-L21) 要求每张尾表的完整随机数组各自均匀，两张表之间允许相关。 |
| [键编码](v17/GatePath.lean#L18-L32) 与 [首次读取](v17/V17Register.lean#L47-L69) | 编码器区分工作量闸门、试探和回执后的查询键。表中费率必须合规，回答须能拆成指定类型的值和辅助下标。查表只能使用首读前的状态及其他坐标。 |
| [`Logs` 和 `counts`](v17/V16ParseView.lean#L20-L40) | 原始查询、解析结果和布局一致。试探、键和登记数量满足计数约束。每条路径上，不同的压缩输入数、置换条目数和外部登记数之和不超过 $t$。 |
| [`f`](v17/HybridTargetsTape.lean#L91-L101) | 按顺序读取随机带。过去相同，就能确定是否发生下一次读取、读取的输入及其格式，以及此前已知的登记项。 |
| [`origin`](v17/V17Register.lean#L195-L204) | 在日志满足 `Ready`、没有触发 [参数生成排除项](v17/V16Concrete.lean#L54-L59) 且没有发生码失败时，每条通过检查的记录都要有 [对应的首次读取凭据](v17/V17Register.lean#L164-L176)。Lean 从该 `Source` 前提推出 `connections`。 |

**全额计费。** [`cells`](v17/PermCells.lean#L49-L77) 要求按模拟器的分支概率划分随机带，包括逆向查询。到达叶节点时，输出、置换计数和置换图都要与记录吻合。

**按需生成。** 每次 [新增置换条目](v17/OnlineLoss.lean#L20-L33) 时，对任意取值在 $[0,1]$ 内的有理数值测试，实际期望高于模型期望的部分不得超过该步的置换预算增量。[`Matches`](v17/OnlineLoss.lean#L53-L54) 要求模型的输出与新增条目数的联合分布等于均匀随机带下的联合分布。[`alloc`](v17/V17Frozen.lean#L51-L56) 则要求每条随机带上的条目数至多为公开计数加 [122,881](v17/HybridBudget.lean#L12)。执行树允许至多 $t+122881$ 次新增操作，最终概率界仍使用 $t$。

**手写证明与机检的分工。** 附录 D.3 手写构造 [日志和随机带](../paper/tex/hybrid.tex#L304-L367)，论证 [`Source`](../paper/tex/hybrid.tex#L369-L441)，说明 [通过验证的开封如何对应到失败事件](../paper/tex/hybrid.tex#L443-L462)，并证明 [联合执行分布](../paper/tex/hybrid.tex#L464-L536)。Lean 已证明 [尾码列表界](v17/V17Cost.lean#L49-L53)，并在 [两条主定理中使用](v17/V17Final.lean#L37-L56)。Rust 字节解析、编译后的程序及具体哈希实现仍在机检范围之外。

## 如何复核机检记录

[`#check`](v17/audit/CheckV17.lean#L318-L319) 打印定理类型，[`#print axioms`](v17/audit/CheckV17.lean#L547-L548) 列出证明依赖的公理。[两条主定理的公理记录](v17/v17-axioms.log#L227-L228) 都只列出 `propext`、`Classical.choice` 和 `Quot.sound`。执行前提属于定理参数，要在类型里核对。

从仓库根目录运行 `python -B formal/v17/evidence17.py` 可检查已有记录。要让 Lean 重新检查证明，请按 [编译说明](README.md#reproduction) 操作。
