# 已证明（标量）／保留（矩阵）：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开标量命题。
- **证明路线：** 标量版只有两个乘法交换，除法及 exp 未改变。使用整个 Ext 上的 MUL-COMMUTE，证明两处完整真实执行、TraceSafe、两输出 raw cell 及 frame，tau 无新增限制。合法输入及公开结论均通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

## VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP.Matrix

- **结论：保留。** [RoundedMatrixSites.lean](RoundedMatrixSites.lean) 给出有条件的 `first_site_agrees`、`second_site_agrees`、`conditional_run_agrees`，未声明无条件公开结论。
- **缺口与本轮尝试：** 实际源码已分解，两个 logit 除法之外的完整 Sinkhorn 循环、dot 和 store 片段逐字相同；B 档 conditional_run_agrees 现在进一步使用共享 ReciprocalExceptional.reciprocal_all_denominators，在两处实际 reached-state 的 numerator finite/grid guard 下覆盖所有 tau（包含零和非有限值），不再要求 tau 有限非零。标准输入界保证 FP32 load 有限，但 .fp32 load grid 与表规则所用的 .real grid 未公理化等同，尚不能推出两次所需 numerator guard；也缺完整公共 IO 的安全和 frame 连接。未获得整表合法舍入下的不同输出反例。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

