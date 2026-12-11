# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.VectorAdd.RoundedFP

- **结论：等价。** [Proofs/FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明原公开命题。
- **证明路线：** 保留实际 FP32 load、add、store。共享 `MaskedBinaryAdd.roundedGood` 在整个 Ext（含非有限值）上证明实际 rounded add 交换律，因此不需要旧局部 finite guard；显式证明两边执行成功、TraceSafe、完整 raw cell 写回等价和外部 frame，再用 `RoundedKernelPair.of_strict_on` 闭合。 `legal_inputs` 给出整表合法输入，公开定理与关键引理均通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

