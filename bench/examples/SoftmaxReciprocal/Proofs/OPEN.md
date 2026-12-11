# 保留：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.SoftmaxReciprocal.RoundedFP

- **结论：保留。** 条件定理见 [FPEquiv.lean](FPEquiv.lean)，未声明无条件公开结论。
- **缺口与本轮尝试：** 复用 Legacy 的 original_run/reciprocal_run，在实际 rounded 后端以 Representable.rewrite_at 应用 DIV-MUL-RCP，已证明含完整写回、双边 TraceSafe、frame 的 `conditional_equivalence`。其 denominatorGuards 是实际加载、max、sub、tl.exp、sum 后的分子和分母有限且分母非零（有限 guard 还需在对应 .real grid）。仍不能由公开输入和任意 B、任意有效 reduction plan 统一推出分母不过溢且满足 guard；StandardInputs 单独不限制规约长度。未证出整表合法舍入下的输出反例，故不把条件结论登记为完成。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。条件定理通过 #axiomsClean，无新增公理。未提供 GPU 计时。

