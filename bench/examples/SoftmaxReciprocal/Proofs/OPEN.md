# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.SoftmaxReciprocal.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开命题；B 档条件定理已由更强的无条件结论取代。
- **证明路线：** [RoundedGuards.lean](RoundedGuards.lean) 由标准输入界、实际 FP32 load、max、减法以及 tl.exp 的 log2(e) 乘法和舍入证明每个分子有限可表示。任意规约树的分母若有限必在 .real grid，但无需假设分母不过溢或非零；共享 ReciprocalExceptional.reciprocal_all_denominators 对有限非零调用表内 DIV-MUL-RCP，对 0、±Inf、NaN 分别直接计算 Ext 的除法、乘法和舍入（DIV-ONE 给出 divFull(0)=0）。因此无需新增规约上界。复用 Legacy 的 original_run/reciprocal_run，完成双边 TraceSafe、全部实际 BF16 写回、外部 frame 和合法输入见证。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。公开定理及关键引理通过 #axiomsClean，无新增公理。未提供 GPU 计时。

