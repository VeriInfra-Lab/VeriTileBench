# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.Welford.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 反证公开参数化命题的一个形式化实例，不主张所有实际可运行 tile 都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，公开形状 N=2^64、stride=1，输入全部为 1，均满足公开 StandardInputs 及 admissible（仅 0<N）。源程序 tl.full((),N,tl.uint64) 的实际计数回绕为 0；两遍法求和=N，输出 mean=+Inf，在线循环逐步使用 i.to(fp32)+1，完整归纳证明其 mean=1、M2=0，实际写回 mean=1。复用 Legacy 的实际代码分解，新的 ConstantWelford proof pattern 以源代码相等式连接，包含全部循环的成功执行及 TraceSafe；不展开 2^64 次循环。旧证明的 N<2^64 及 CountConversion 上界未包含在公开题面。这是形式公开合同缺失的反例，不是现实 GPU 可以分配该尺寸的断言。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

