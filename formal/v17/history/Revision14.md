# Column Switch · Lean 4 机检进展

CST2 匿名私稿 · V14 · 2026 年 12 月 20 日

**双 Bear 域的原版 Hybrid 首表已经有直接的 Lean 证明。** 在 $n=65\,536$、$k=16\,384$、$T=30\,920$ 下，列表大小最多为 $162\,578\,044\,189$。原配置沿用 $108/41/32$ 次抽样、原工作量门和原表长。这个改进只涉及证明，未更改 Rust、论文或计时数据。

## 首表如何去掉外部列表假设

`CST2.HybridArkBridge.sharp` 调用了随包附带的 ArkLib 有限插值定理。采用移位高度参数 $(m,M,\mu,\ell,h)=(96,43,181,1,7000)$，Lean 核对了行数上界 $64\,464\,654\,172\,160$ 严格小于列数 $64\,473\,083\,502\,927$。随后 `finite` 证明

$$
L\le\left\lfloor
\frac{65\,536\cdot36\,062\,576\,727}{30\,920-16\,384+1}
\right\rfloor=162\,578\,044\,189.
$$

`HybridDKT.list_on_slots` 把标量列表界转到任意可见行子集。`HybridArkBridge.certified_tight` 给出有效锚点对的存在性，并证明双锚及投影的联合坏事件满足

$$
2^{128}\Pr[\mathrm{Bad}_{\mathrm{head}}]<0.000007281.
$$

`HybridArkHistory.conditional` 将计数界用于抽取锚点前已固定的历史。它允许声明依赖锚点，要求两阶段抽样满足各自的条件分布，并且实际失败事件包含在所计数的坏事件内。先观察投影结果再选择历史，会超出该引理的范围。

旧的 `HybridDKT.certified` 保留论文通式 `FirstOrder51` 入参，便于逐式核对。上面的直接证明仅处理所需有限参数，无需该入参。另有独立的 Johnson 备用证明，在 $T=32\,768$ 下得到 $L\le16\,384$，程序参数表保守取 $16\,385$。

## 协议层已经覆盖到哪里

| 入口，均在 `CST2` 下 | 新增结果 |
| --- | --- |
| `HybridLocal` 和 `HybridLocalSwitch` | 双域主配置和四套 Johnson 备用参数的预算，以及两次换码、三步折叠在两个域上的 12 项检查。 |
| `HybridRaw.D_le_M` | 从允许重复查询的原始压缩日志推出 $D\le M$。 |
| `HybridExperiment.replay`、`HybridTargetsTape.expected` | 在解析和在线性条件下恢复冻结路径、唯一工作凭据并计算自适应目标费用。47 个层级，起始状态最多 212,990 个。 |
| `HybridLocalSetup.certified` | 在逐行随机词满足均匀边缘分布时，设置超限概率小于 $2^{-169}$。 |
| `HybridLocalWire.tight`、`HybridLocalMean.certified` | 通信模型下主配置上限为 103,528 字节。在给定前缀占用概率时，均值位于 96.421 与 96.422 KiB 之间。 |
| `Hybrid.certified`、`Hybrid.indexed`、`HybridOnline.full` | 合并共享压缩、工作门、设置和置换费用。索引设置单独预留 122,881 次调用。在线版本处理全部计费的双向理想置换程序。 |

在 $1\le t\le2^{128}$ 及对应模型前提下，合并定理给出 $\Pr[\mathrm{Bad}]<0.843751\, t/2^{128}$。**完整 Hybrid 安全定理仍有协议实例化前提。** 具体执行必须满足日志解析、因果性、随机流与预算的一致性，给出其余门事件的条件概率、尾码生成失败界和排除坏事件后的提取正确性。源码中可直接查看 `GateCharge.Log`、`HybridExperiment.View`、`Hybrid.SoundOff`、`HybridOnline.Run` 和 `PermCells.Nodes` 的字段。

最值得继续补的是从具体 Hybrid 验证器的接受记录构造提取结果，消去 `Hybrid.SoundOff` 这一入参。Rust 实现对应性及具体哈希函数的理想化仍需单独说明。

## 复核与重放

新增 38 个 CST2 模块、193 条定理和引理，累计 575 个模块、2,706 条结果。另附 146 个 ArkLib 上游模块。上版 537 个 CST2 源文件逐字节保留。新增声明的 `#print axioms` 报告只出现 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。

本次分两批复核 Hybrid 所需的 156 个 CST2 模块，共 828 条结果。首批 132 个模块、700 条结果在干净目录编译，另 24 个模块、128 条结果复用核过源码摘要的依赖。其他旧模块沿用上版检查记录。`theorems.tsv` 给出源码位置及公理依赖，`signatures.txt` 保留定理类型和主要接口。

在解压目录运行以下命令。首行只需 Python 3.11 或更新版本。实际重编使用 Lean 4.36.0、Git 和 `versions.json` 固定的预编译依赖，将 `PKGS` 换成对应的 `.lake/packages` 路径。第二行只复核首表及其条件概率，第三行覆盖全部新增工作。

```sh
python -B evidence14.py
python -B verify.py --packages PKGS --part head14 --jobs 3 --threads 1
python -B verify.py --packages PKGS --part hybrid --jobs 3 --threads 1
```
