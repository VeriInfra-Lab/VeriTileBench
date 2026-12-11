# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.FloatDTypeSoftmax.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 给出原公开参数化命题的一个具体合法实例，不主张所有形状都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，B=2，x=[-1,0]；真实 FP64 exp 和 sum 后，第一格直接除法与先除后乘的最近偶数结果分别为 4844817940265606/2^54 和 4844817940265607/2^54。该模型的 FP32 .real 槽算术/末尾 cast 是 exactSingle 的定义，因此最后公开写回仍不同（不声称严格硬件 FP32 cast 后逐位不同）。复用 Legacy 的 original_run/reciprocal_run 并验证实际安全。 `strong_counterexample` 与公开反证通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

