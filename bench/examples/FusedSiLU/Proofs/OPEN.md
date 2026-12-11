# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.FusedSiLU.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 直接复用 Legacy 引用的 FusedSiLUFPEquiv.unfused_run/fused_run（对任意 Algebra 成立）。实际 fp64 运算、两次 scratch store/load、末尾 bf16 cast 全部保留；两边逐格 raw cell 相同，scratch 仅在公开 frame 许可的地址写入，两边完整 TraceSafe 由公开 IO 边界证明。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

