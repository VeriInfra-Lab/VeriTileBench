# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.OnlineSoftmax.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 给出原公开参数化命题的一个具体合法实例，不主张所有形状都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，B=3，x=[0,1,2]；libdevice.exp(-1)=e1=12343986/2^25，exp(-2)=e2=9082197/2^26。批量与在线正常化在最后一格分别写入 1/(e2+e1+1) 和 1/(e1*(e1+1)+1)，e1²≠e2。复用 Legacy 的 batch_run/online_output_run，完整三轮执行、真实写回和 TraceSafe 均覆盖。 `strong_counterexample` 与公开反证通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

