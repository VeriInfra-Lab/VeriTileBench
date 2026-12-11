# 仅凭题面漏洞反证（有界域未找到数值反例）

## VeriTile.Bench.Examples.Welford.RoundedFP

- **结论：仅凭题面漏洞反证：N < 2^64 内未找到数值反例。** [FPEquiv.lean](FPEquiv.lean) 保留形式成立的 refutation inequivalence；不能把它算作两遍算法与在线算法的数值差异。
- **保留的公开合同反例：** nearestExactSingle（整表 nearestExactSingle_admitsTable），N=2^64、stride=1，x 全 1，满足 StandardInputs、InBounds、InputCells 及公开 admissible（仅 0<N）。两遍法的 tl.full((),N,tl.uint64) 回绕成 0，求和为 N，BF16 mean 写回 +Inf；在线法以 i.to(tl.float32)+1 更新，mean=1、M2=0，BF16 mean 写回 1。两边实际成功执行且 TraceSafe。RealCorrect 的 hWord : N < 2^64 未出现在公开 FP admissible；因此差异来自整数计数回绕，而非浮点舍入。不能据此断言现实 GPU 能分配这种尺寸。
- **为何小 N 数值反例未出现：** [Roundings.lean](../../../support/FP/Rounded/Roundings.lean) 中 exactSingle 的 arith k ∧ p = some .fp32 ∧ d = .real 分支直接返回 .fin x，包含普通加减乘及 divFull，连 /3 都不舍入。显式 FP32 标签的 .real 算术不是逐操作 IEEE FP32 RNE。FP32 load（目标 dtype .fp32）仍按 24 位有效数字舍入；BF16 cast（目标 dtype .bf16）仍按 8 位有效数字舍入。带 FP32 标签的自然数转换及加 1 精确；当 0<N<2^64，末尾真实 uint64 count 也是 N。有限输入加载后，两种均值/方差在精确实数下相同，最后相同的 BF16 cast 不会制造差异。
- **有界搜索（非 GPU、非 Lean 反证）：** scratch Python fractions.Fraction 逐式模拟精确 tagged 算术、FP32 load RNE 和 BF16 RNE；35 个二进制有理数（[-3,3] 步长 1/4、±2^15、±2^-149、±2^-150、255/256、257/256、1±2^-24）。N=2,3,4 枚举每个非降序多重组合及其逆序，另每个 N 随机抽取 5000 个 dyadic 行（固定种子 0xC0FFEE，指数 -149..10，截断到标准界）。分别比较 6,260 / 20,540 / 152,630 行，共 179,430 次，精确 mean/variance 及 BF16 mean/variance 均一致；搜索不是对所有输入的穷举。
- **新增已证明的条件结果：** [BoundedExactSingle.lean](BoundedExactSingle.lean) 的 bounded_outputs 对固定 Single.back（nearestExactSingle 和现成的 Single.plans）、0<N<2^64、有限 FP32 加载样本、两个输出 region 不同，证明两个真正的 kernel 都 exec=some，且最终完整内存相等（包括 mean、variance 和 frame）。共享 [ExactWelfordStats.lean](../../../support/FP/Rounded/ExactWelfordStats.lean) 将现成 WelfordInduction、实数 welford_eq_two_pass、精确 reduction 和相同 BF16 cast 连接起来，并用 standard_load_finite 证明标准界内 FP32 load 有限；该实际源码使用的 FP32 profile 不改变执行。这不是对任意整表合法舍入或完整 IO/TraceSafe 判断的无条件等价定理；真正有界数值反证仍未完成。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **公开规格与范围：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** RoundedKernelPair.equiv_iff、Pair.EquivalentFor、StandardInputs、AdmitsTable（含 MMA-ADD-ZERO）。无新增公理；strong_counterexample、inequivalence 与 bounded_outputs 均有 #axiomsClean。未提供 GPU 计时。
