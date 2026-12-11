# 已证明（标量）／保留（矩阵）：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开标量命题。
- **证明路线：** 标量版只有两个乘法交换，除法及 exp 未改变。使用整个 Ext 上的 MUL-COMMUTE，证明两处完整真实执行、TraceSafe、两输出 raw cell 及 frame，tau 无新增限制。合法输入及公开结论均通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

## VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP.Matrix

- **结论：保留。** [RoundedMatrixSites.lean](RoundedMatrixSites.lean) 给出有条件的 `first_site_agrees`、`second_site_agrees`、`conditional_run_agrees`，未声明无条件公开结论。
- **缺口与本轮尝试：** 实际源码已分解，两个 logit 除法之外的两份完整 Sinkhorn 循环、dot 和 store 片段逐字相同；在真实 reached-state 的 finite/nonzero guard 下应用 Representable.rewrite_at，得到完整 kernel 的 conditional_run_agrees（含整个执行，但不声称无条件成功或 TraceSafe）。公开 tau 无有限/非零约束（例如 tau=0 合法），输入的 .fp32 load grid 也非公理化等同于规则的 .real grid，无法直接推出两次实际 guard。尚待完整安全、输出及 frame 桥接。tau=0 本身不是已证反例，当前未获得整表见证的不同输出。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

