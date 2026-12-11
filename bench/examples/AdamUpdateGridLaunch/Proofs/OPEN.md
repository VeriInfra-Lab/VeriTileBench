# 已证明：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.AdamUpdateGridLaunch.RoundedFP

- **结论：等价。** [FPEquiv.lean](FPEquiv.lean) 的 `specification equivalence` 直接证明公开命题。
- **证明路线：** 证明实际 rounded 后端下两个比较和所有分支的执行一致，以及动量加法在整个 Ext 上的交换；两份原地 p、exp_avg 写回均有安全地址及相同 raw cell、外部 frame。标量 lr、wd、b1、b2 不加条件。 合法输入见证及公开定理通过 `#axiomsClean`。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

