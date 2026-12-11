# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.LogExp.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 给出原公开参数化命题的一个具体合法实例，不主张所有形状都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，B=1，x=[1]。exp 的 fp32 结果是 2850325/1048576；Mathlib 有理界限经过最近偶数舍入证明 log 的 fp32 结果为 1-2^(-24)。实际分支 0.5<|a|≤80 选原输入，候选输出 1；public .real cast 在该模型保留值。复用 Legacy 的实际执行，单独证明 default-precision 到真实 tagged 源码的连接及安全。 `strong_counterexample` 与公开反证通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

