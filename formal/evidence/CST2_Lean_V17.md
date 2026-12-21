# Column Switch 双锚 Hybrid · Lean 冻结说明

CST2 匿名私稿 · V17 · 2026 年 12 月 20 日

## 冻结结论

V16 唯一留在主定理参数里的列表概率上界已由 Lean 证明。BabyBear 和 KoalaBear 共用同一份证明。对于 \(1\le t\le 2^{128}\)，在下述类型化执行与模拟条件下，`V17Frozen.paper` 和 `V17Frozen.indexed` 都得到

\[
  \Pr[\mathrm{Result.bad}] <
  \frac{843751}{10^6}\frac{t}{2^{128}}.
\]

这里的失败事件指至少一条通过检查的开封未能提取出唯一且求值正确的打包见证。`paper` 对应经典双向理想置换程序，`indexed` 对应匹配的在线执行，后者允许另计至多 122,881 次设置调用。两条定理对原始输出计费。所有声明都在 `CST2` 命名空间下。

## 六项概率如何闭合

两张尾表的长度分别为 32,768 和 8,192。每张表各有三类失败事件，界同时覆盖事后选定的中心和合规见证。

| 每张表的事件 | 单表失败概率上界 | Lean 入口 |
| --- | ---: | --- |
| 投影最大类总负载超限 | \(2^{-164}\) | `V17Index.projected` |
| 共线六元组的熵不等式失效 | \(2^{-160}\) | `V17Cost.line` |
| 剩余稀疏集的熵不等式失效 | \(2^{-160}\) | `V17Cost.rem` |

`V17Cost.sharp` 仅需支持的素数、\(F\) 的特征与 \(|F|=p^2\)。它对 V16 原有的六项概率和直接证明

\[
  \Delta_{\rm list}\le
  2(2^{-164}+2\cdot 2^{-160})
  =\frac{33}{2^{163}}
  =4.125\cdot 2^{-160}.
\]

V16 的充足预算是 \(13\cdot2^{-160}\)。`V17Setup.physical` 将新界转移到实际随机字数组的完成事件，`V17Setup.combined` 加入距离失败与重试超时。`V17Setup.rounded` 认证了整个设置阶段的上界

\[
  \Pr[\mathrm{setup}] <
  \frac{33}{2^{163}}+\frac1{2^{169}}+\frac1{2^{255}}
  < 4.127\cdot 2^{-160}.
\]

投影部分先用秩势控制固定碰撞模式，再通过删除一条消息的双计数控制总负载。两类熵证明共享 `V17Walk.uniform`。`V17Line.model` 处理共线六元组的成对得分，`V17Row.model` 处理带投影惩罚的三元组得分。`V17Local.update` 构造适用于同一切片内所有见证的共同先验更新。按命中数排列后，对所有前缀同时控制代价，再用分部求和合并。`V17Trim.limit` 利用随机带空间有限，统一消去平滑误差，无需按精度重复支付失败概率。

## 逐键对应与模型边界

`V17Register.Table` 按首次读取前的状态和去掉当前答案的随机带选择请求。`V17Register.before` 证明改写当前答案不改变首次读取状态，`V17Turn.prefix_eq` 证明相同历史给出相同的换码测试。`V17Register.recover` 从请求、回执和样本解码推出整键测试函数相等。`V17Register.connections` 随后导出 V16 要求的逐键对应。冻结入口不再直接接收 `scores` 或 `connections`。

适用时仍需满足以下执行条件。

- `V16RankComplete.Blocks` 要求每张表的完整随机字数组均匀，两张表可以相关。
- `V17Register.Source` 要求经检查的记录对应真实首查表项、有效回执、正确费率和样本拆分。执行还需满足日志计数与在线一致性条件。
- `paper` 要求理想置换模拟的分区条件 `PermCells.Nodes`。`indexed` 要求执行匹配和调用分配条件。

本次冻结覆盖类型化协议的数学证明。Rust 字节解析器、可执行程序、具体哈希及置换实现与上述模型的逐步对应均在范围之外。

## 复核与版本记录

本版新增 59 个模块和 228 条命名定理或引理。项目累计 722 个模块、3,285 条索引结果，另附 146 个 ArkLib 源文件。V16 的 663 份项目源码逐字节未改。

全部新增模块在独立目录用 Lean 4.36.0 重新编译，警告按错误处理，沿用旧版依赖接口。另从空构建目录重建 `v17-core` 的 76 个项目模块，仅使用已锁定的外部依赖。没有从零重编整个历史工程。联合导入的公理报告仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。

解压后用 Python 3.11 或更新版本运行前两行，即可核对留存证据和依赖图。后两行用于重新编译，需 Lean 4.36.0 与 Git，将 `PKGS` 替换成 `versions.json` 所列版本的预编译依赖目录。

```sh
python -B evidence17.py
python -B verify.py --plan --part v17
python -B verify.py --packages PKGS --part v17-core --jobs 3 --threads 1
python -B verify.py --packages PKGS --part v17 --jobs 3 --threads 1
```

`FREEZE.json` 记录 V16 压缩包和本版 Lean 源码树的 SHA-256。`SHA256SUMS` 覆盖其余文件。核对主定理请看 `audit/signatures17.txt`，核对逐条证明请看 `theorems.tsv`、`v17-axioms.log`、`strict17.log` 和 `cold17.log`。`history/` 中的旧版说明仅对应各自版本。
