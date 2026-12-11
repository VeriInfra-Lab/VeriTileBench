# 保留：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP

- **结论：保留。** [FPEquiv.lean](FPEquiv.lean) 未声明无条件公开结论。
- **题面修订：** 公开 [FPEquiv.lean](../FPEquiv.lean) 的 admissible 由 `0 < N` 改为 `0 < N ∧ N < 2^64`，与 RealCorrect 的 `hWord` 及源码 `tl.full((), N, tl.uint64)` 的计数范围一致。此前 N≥2^64 的计数回绕反证只依赖题面漏写的上界，不反映浮点数值差异，已随修订删除（RoundedCountWrap 等模块）。
- **已证明的条件结果：** [BoundedExactSingle.lean](BoundedExactSingle.lean) 的 `bounded_outputs`：在 nearestExactSingle、0<N<2^64、有限 FP32 加载值下，两份真实 kernel 都执行成功，最终完整内存相等（两遍法与在线法的全部 BF16 y及 frame）。共享 [ExactWelfordStats.lean](../../../support/FP/Rounded/ExactWelfordStats.lean) 连接 WelfordInduction、实数 welford_eq_two_pass 与精确 reduction。
- **缺口：** 公开结论要求对所有满足 AdmitsTable 的舍入成立，并含完整 IO、TraceSafe 与 frame；当前只覆盖 nearestExactSingle 这一种舍入。AdmitsTable 中的 FmaContract 强约束 fp32 加乘的舍入，预期等价可证，但尚未证明。
- **数值搜索（非 GPU、非 Lean 证明）：** 精确有理数模拟 N=2,3,4 的枚举与随机样本，未发现不同输出；在 nearestExactSingle 下 fp32 标签的 .real 算术精确，见 [Roundings.lean](../../../support/FP/Rounded/Roundings.lean)。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **公开规格与范围：** 直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。`bounded_outputs` 通过 #axiomsClean，无新增公理。未提供 GPU 计时。
