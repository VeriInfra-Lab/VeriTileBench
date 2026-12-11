# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.FusedSwiglu.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 直接复用 Legacy 引用的 FusedSwigluFPEquiv.unfused_run/fused_run；源码降低后的 fused 运算与未融合版都执行 BF16 中间值的 FP32 cast，故任意 Algebra 下输出公式相同。证明 mask 生效时两边的 TraceSafe、完整 raw cell 写回和合法 scratch frame。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

