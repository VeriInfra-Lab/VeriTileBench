# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.StableLogSumExp.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 给出原公开参数化命题的一个具体合法实例，不主张所有形状都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，B=2，x=[-183/256,-172/256]。Mathlib Taylor 误差界与最近偶数精确证明原始 exp 规约=16777527/16777216；candidate 的 shifted sum*exp(max)=281480194639215/281474976710656，落在其真实 keep 分支。两边最终 BF16 分别为 155/2^23 和 156/2^23。复用 Legacy 的 direct_run/candidate_run，显式连接原公开实际后端并验证安全。未使用旧 Unconditional 的非整表模型。 `strong_counterexample` 与公开反证通过 #axiomsClean。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

