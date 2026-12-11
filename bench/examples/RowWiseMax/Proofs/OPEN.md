# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.RowWiseMax.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 直接复用 Legacy 的 RowWiseMaxFPEquiv.original_run/inlined_run；由公开 admissible 的正块尺寸与 IO 边界证明执行安全、相同完整输出和外部 frame，不需要额外数值规则。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

