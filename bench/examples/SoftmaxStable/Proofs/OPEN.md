# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.SoftmaxStable.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 给出原公开参数化命题的一个具体合法实例，不主张所有形状都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle（nearestExactSingle_admitsTable）、withSeed reduction plan；B=1，x=[128]，实际 libdevice.exp(128) 溢出为 +Inf，原版 Inf/Inf 写入 BF16 NaN；稳定版先减 max 得 0，exp=1，真实写入 BF16 1。复用 Legacy 的 naive_run/stable_run 并检查安全、标准输入与唯一序列化。 `strong_counterexample` 与公开反证通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

