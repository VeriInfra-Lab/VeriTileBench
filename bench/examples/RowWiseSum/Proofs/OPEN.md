# 保留：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.RowWiseSum.RoundedFP

- **结论：保留。** 条件定理见 [FPEquiv.lean](FPEquiv.lean)，未声明无条件公开结论。
- **缺口与本轮尝试：** 复用 Legacy 的 original_run/reversed_run，已证明实际 loaded-value reduction 的 `reduction_agrees` 以及含 TraceSafe、完整输出、frame 的 `conditional_equivalence`，调用公共 SumRewrite.rewrite_sound、normalize、sorted_lanes、value_reindex。未能从 StandardInputs 推出 reductionGuards：归一化路径中每个中间操作数既要有限，又要位于 FP32 .real grid；load 的 .fp32 grid 与 .real grid 的一致性没有通用公理，公开 B 也无规约长度上界。SumBound.tree_finite 的显式大小条件未包含在公开题面。当前未找到整表合法舍入的真实输出反例，不能把普通 IEEE 非结合性的反例直接用在 AdmitsTable 下。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。条件定理通过 #axiomsClean，无新增公理。未提供 GPU 计时。

