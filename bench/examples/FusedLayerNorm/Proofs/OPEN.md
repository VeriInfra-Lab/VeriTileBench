# 已反证：公开 RoundedKernelPair 等价

## VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP

- **结论：反证。** [FPEquiv.lean](FPEquiv.lean) 的 `refutation inequivalence` 反证公开参数化命题的一个形式化实例，不主张所有实际可运行 tile 都不等价。
- **证明路线及反例：** 整表合法舍入 nearestExactSingle，公开形状 N=2^64+1、stride=1、ε=1，x 和 gamma 全 1，beta 全 0。公开 admissible 只要求 0<N，所有数据满足标准界；真实 uint64 count 回绕为 1，原两遍平均值=N，方差=N(1-N)^2，sqrt 的 fp32 舍入仍为有限正数，BF16 归一化写回非零（严格界见 RoundedCountValues.lean）。在线循环完整归纳得到 mean=1、M2=0，实际 count=1，最后输出 0。复用 Legacy 的 fused_body 源分解并以定义相等连接共享 ConstantWelford 循环，验证所有真实 load/store 和 TraceSafe。旧证明要求 N < 2^64 与 CountConversion 上界，目前不在公开题面；此形式反例不声称 GPU 可分配该尺寸。
- **旧规格：** [LegacyFPEquiv.lean](LegacyFPEquiv.lean)，原文完整保留。
- **新规格：** [FPEquiv.lean](../FPEquiv.lean)，直接引用现有两份 kernel；只比较标准 Pair 的 pid=0 单次 launch。若原规格包含全 grid，单次 launch 结论不代表完整 grid。
- **关键接口：** `RoundedKernelPair.equiv_iff`、`Pair.EquivalentFor`、`StandardInputs`、`AdmitsTable`（含 MMA-ADD-ZERO）。无新增公理。未提供 GPU 计时。

