# 已证等价：公开 RoundedKernelPair 题目

## VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 中的 specification equivalence (N stride : Nat) (ε : ℝ) (R : Rules) 直接证明公开 original N stride ε ≡[R] candidate N stride ε。没有增加数值条件，包括不限制 ε。
- **公开合同：** 保留 0 < N ∧ N < 2^64（RealCorrect 的 hWord 及源码 uint64 count 范围）；此前仅凭 count 回绕的反证已经删除，不计为数值结论。
- **核心数值引理：** [AdmissionExactness.lean](../../../support/FP/Rounded/AdmissionExactness.lean) 的 admitted_fp32_grid、admitted_fp32_exact、admitted_fp32_div_exact 对每个满足 AdmitsTable 的 rounding 成立。CANCEL 与 MUL-DISTRIB 保证网格上的和、积有限；MUL-RCP-CANCEL、MUL-ASSOC、MUL-ONE 排除非零网格值的零平方；FMA-CONTRACT 令乘积舍入余差的舍入为零，推出任意小正网格点和精确乘法。再用网格逆元、严格递增的加法平移及比值逼近 1，结合 mono 和 exactOn，推出 tagged FP32 .real 网格为所有实数；DIV-ONE 于是强制 divFull 精确。这是当前规则表的模型后果，不是 IEEE FP32 逐位相等的主张。
- **完整证明路线：** [AdmittedWelfordStats.lean](../../../support/FP/Rounded/AdmittedWelfordStats.lean) 的 welford_statistics_exact、two_pass_statistics_exact 复用 WelfordInduction、welford_eq_two_pass 及任何合法 reduction tree 的求和排列证明。标准输入经真实 fp32Load 有限，0<N<2^64 保证 uint64 转换无回绕。 [AdmittedExecution.lean](AdmittedExecution.lean) 的 admitted_outputs 应用实际源执行引理，逐个证明未 profile 的执行与保留 untagged BF16 cast 的 proof profile 相同；两边统计量相等，后续同一 sqrt、affine 运算、相同 gamma/beta load 与 BF16 cast 得到相同完整输出及 frame。sqrt 仍按原 backend 解释（包括异常值），不需要精确或有限假设。both_safe 结合 [WelfordTrace.lean](../../../support/FP/Rounded/WelfordTrace.lean) 验证完整循环、重读及写回安全。公开证明从 InBounds/InputCells/StandardInputs 提取所有前提，覆盖两侧全部序列化、TraceSafe、成功执行、全部输出及 frame。
- **非空真检查：** legal_inputs 给每个满足公开尺寸合同的 N 与任意 ε 实际全零输入、完整内存绑定和 nearestExactSingle_admitsTable 见证。
- **参考：** [BoundedExactSingle.lean](BoundedExactSingle.lean) 的固定后端 bounded_outputs 与 [LegacyFPEquiv.lean](LegacyFPEquiv.lean) 原样保留。此前 N=2,3,4 的精确有理数模拟未见数值反例，但公开结论不依赖模拟。
- **范围：** pid=0 单次 launch；不宣称 GPU 实测、IEEE bitwise 相等或性能加速。规则条件限于当前 AdmitsTable。公开定理及关键引理均通过 #axiomsClean，仅使用标准公理。
