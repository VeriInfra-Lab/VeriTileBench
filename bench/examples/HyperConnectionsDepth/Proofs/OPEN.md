# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.HyperConnectionsDepth.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 中对应命名空间的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 标量版证明完整实际 kernel 执行，最终 ADD-COMMUTE 对整个 Ext 无条件成立，两个最终 cell 一致，TraceSafe 与 frame 明确验证。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

## VeriTile.Bench.Examples.HyperConnectionsDepth.RoundedFP.Matrix

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 中对应命名空间的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 矩阵版分解实际源代码的 prefix、Sinkhorn 完整循环和 tail，建立寄存器及内存不变量；在实际 rounded dotWithOptions 执行后使用整个 Ext 的 ADD-COMMUTE，证明逐格输出、双边 TraceSafe 和 frame。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

