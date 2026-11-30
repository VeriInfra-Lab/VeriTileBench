import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Stage367

def code (rows : Nat) : ComputeKernel :=
  let vbmm_4_ptr : RegionName := "vbmm_4"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r69_z = tl.arange($(rows))
    r69_lane = tl.arange($(8))
    r69_value = tl.sum(tl.load($(vbmm_4_ptr) + ((((r69_z[:, None] / $(8192)) % $(2)) * $(196608)) + (r69_lane[None, :] * $(24576)) + ((r69_z[:, None] % $(64)) * $(128)) + ((r69_z[:, None] / $(64)) % $(128)) + $(16384)), dtype=tl.bfloat16), axis=1)
    r69_value = r69_value.to(tl.bfloat16)
    r69_value = tl.broadcast_to(r69_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r69_z, r69_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 393216 ≤ b "vbmm_4") (rowsFit : rows ≤ 16384) (write : rows ≤ b "vsum_1") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 16384).surfaceBody = (Kernels.original.surfaceBody.drop 367).take 6 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 367).take 6) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (arithmetic rest) WitnessBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage367

namespace Stage408

def code (rows : Nat) : ComputeKernel :=
  let vbmm_5_ptr : RegionName := "vbmm_5"
  let vmul_25_ptr : RegionName := "vmul_25"
  triton {
    r77_z = tl.arange($(rows))
    r77_value = (tl.load($(vbmm_5_ptr) + ((((r77_z / $(32768)) % $(2)) * $(196608)) + (((r77_z / $(4096)) % $(8)) * $(24576)) + (((r77_z / $(32)) % $(128)) * $(192)) + (r77_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r77_value = r77_value.to(tl.bfloat16)
    r77_value = tl.broadcast_to(r77_value, [$(rows)])
    tl.store($(vmul_25_ptr) + r77_z, r77_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 393216 ≤ b "vbmm_5") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_25") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 408).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 408).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage408

namespace Stage413

def code (rows : Nat) : ComputeKernel :=
  let vbmm_5_ptr : RegionName := "vbmm_5"
  let vmul_26_ptr : RegionName := "vmul_26"
  triton {
    r78_z = tl.arange($(rows))
    r78_value = (tl.load($(vbmm_5_ptr) + ((((r78_z / $(32768)) % $(2)) * $(196608)) + (((r78_z / $(4096)) % $(8)) * $(24576)) + (((r78_z / $(32)) % $(128)) * $(192)) + (r78_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r78_value = r78_value.to(tl.bfloat16)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(vmul_26_ptr) + r78_z, r78_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 393216 ≤ b "vbmm_5") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_26") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 413).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 413).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage413

namespace Stage418

def code (rows : Nat) : ComputeKernel :=
  let vbmm_5_ptr : RegionName := "vbmm_5"
  let vneg_1_ptr : RegionName := "vneg_1"
  triton {
    r79_z = tl.arange($(rows))
    r79_value = -tl.load($(vbmm_5_ptr) + ((((r79_z / $(32768)) % $(2)) * $(196608)) + (((r79_z / $(4096)) % $(8)) * $(24576)) + (((r79_z / $(32)) % $(128)) * $(192)) + (r79_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r79_value = r79_value.to(tl.bfloat16)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(vneg_1_ptr) + r79_z, r79_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 393216 ≤ b "vbmm_5") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vneg_1") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 418).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 418).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage418

namespace Stage433

def code (rows : Nat) : ComputeKernel :=
  let vbmm_5_ptr : RegionName := "vbmm_5"
  let vmul_28_ptr : RegionName := "vmul_28"
  triton {
    r82_z = tl.arange($(rows))
    r82_value = (tl.load($(vbmm_5_ptr) + ((((r82_z / $(32768)) % $(2)) * $(196608)) + (((r82_z / $(4096)) % $(8)) * $(24576)) + (((r82_z / $(32)) % $(128)) * $(192)) + (r82_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r82_value = r82_value.to(tl.bfloat16)
    r82_value = tl.broadcast_to(r82_value, [$(rows)])
    tl.store($(vmul_28_ptr) + r82_z, r82_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 393216 ≤ b "vbmm_5") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_28") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 433).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 433).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage433

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceDense
