import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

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

namespace Stage609

def code (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vpow_5_ptr : RegionName := "vpow_5"
  triton {
    r115_z = tl.arange($(rows))
    r115_value = ((tl.load($(vrsqrt_ptr) + ((((r115_z / $(128)) % $(2)) * $(128)) + (r115_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r115_z / $(128)) % $(2)) * $(128)) + (r115_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r115_z / $(128)) % $(2)) * $(128)) + (r115_z % $(128))), dtype=tl.float32)))
    r115_value = r115_value.to(tl.float32)
    r115_value = tl.broadcast_to(r115_value, [$(rows)])
    tl.store($(vpow_5_ptr) + r115_z, r115_value)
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
    (read0 : 256 ≤ b "vrsqrt") (rowsFit : rows ≤ 256) (write : rows ≤ b "vpow_5") :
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
    (code 256).surfaceBody = (Kernels.original.surfaceBody.drop 609).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 609).take 5) s t := by
  let t := evaluate rest 256 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage609

namespace Stage614

def code (rows : Nat) : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vmul_39_ptr : RegionName := "vmul_39"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(vsum_3_ptr) + ((((r116_z / $(128)) % $(2)) * $(128)) + (r116_z % $(128))), dtype=tl.float32) * -0.5)
    r116_value = r116_value.to(tl.float32)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(vmul_39_ptr) + r116_z, r116_value)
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
    (read0 : 256 ≤ b "vsum_3") (rowsFit : rows ≤ 256) (write : rows ≤ b "vmul_39") :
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
    (code 256).surfaceBody = (Kernels.original.surfaceBody.drop 614).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 614).take 5) s t := by
  let t := evaluate rest 256 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage614

namespace Stage619

def code (rows : Nat) : ComputeKernel :=
  let vmul_39_ptr : RegionName := "vmul_39"
  let vpow_5_ptr : RegionName := "vpow_5"
  let vmul_40_ptr : RegionName := "vmul_40"
  triton {
    r117_z = tl.arange($(rows))
    r117_value = (tl.load($(vmul_39_ptr) + ((((r117_z / $(128)) % $(2)) * $(128)) + (r117_z % $(128))), dtype=tl.float32) * tl.load($(vpow_5_ptr) + ((((r117_z / $(128)) % $(2)) * $(128)) + (r117_z % $(128))), dtype=tl.float32))
    r117_value = r117_value.to(tl.float32)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(vmul_40_ptr) + r117_z, r117_value)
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
    (read0 : 256 ≤ b "vmul_39") (read1 : 256 ≤ b "vpow_5") (rowsFit : rows ≤ 256) (write : rows ≤ b "vmul_40") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 256).surfaceBody = (Kernels.original.surfaceBody.drop 619).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 619).take 5) s t := by
  let t := evaluate rest 256 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage619

namespace Stage624

def code (rows : Nat) : ComputeKernel :=
  let vmul_40_ptr : RegionName := "vmul_40"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  triton {
    r118_z = tl.arange($(rows))
    r118_value = (tl.load($(vmul_40_ptr) + ((((r118_z / $(32768)) % $(2)) * $(128)) + ((r118_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r118_value = r118_value.to(tl.float32)
    r118_value = tl.broadcast_to(r118_value, [$(rows)])
    tl.store($(vdiv_1_ptr) + r118_z, r118_value)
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
    (read0 : 256 ≤ b "vmul_40") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vdiv_1") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 624).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 624).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage624

namespace Stage629

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  let vpow_6_ptr : RegionName := "vpow_6"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = ((tl.load($(vto_copy_16_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(256)) % $(128)) * $(256)) + (r119_z % $(256))), dtype=tl.float32)))
    r119_value = r119_value.to(tl.float32)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(vpow_6_ptr) + r119_z, r119_value)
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
    (read0 : 65536 ≤ b "vto_copy_16") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vpow_6") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 629).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 629).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage629

namespace Stage634

def code (rows : Nat) : ComputeKernel :=
  let vpow_6_ptr : RegionName := "vpow_6"
  let vmul_41_ptr : RegionName := "vmul_41"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = (tl.load($(vpow_6_ptr) + ((((r120_z / $(32768)) % $(2)) * $(32768)) + (((r120_z / $(256)) % $(128)) * $(256)) + (r120_z % $(256))), dtype=tl.float32) * 2.0)
    r120_value = r120_value.to(tl.float32)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(vmul_41_ptr) + r120_z, r120_value)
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
    (read0 : 65536 ≤ b "vpow_6") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_41") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 634).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 634).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage634

namespace Stage639

def code (rows : Nat) : ComputeKernel :=
  let vdiv_1_ptr : RegionName := "vdiv_1"
  let vmul_41_ptr : RegionName := "vmul_41"
  let vmul_42_ptr : RegionName := "vmul_42"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = (tl.load($(vdiv_1_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(256)) % $(128)) * $(256)) + (r121_z % $(256))), dtype=tl.float32) * tl.load($(vmul_41_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(256)) % $(128)) * $(256)) + (r121_z % $(256))), dtype=tl.float32))
    r121_value = r121_value.to(tl.float32)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(vmul_42_ptr) + r121_z, r121_value)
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
    (read0 : 65536 ≤ b "vdiv_1") (read1 : 65536 ≤ b "vmul_41") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_42") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 639).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 639).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage639

namespace Stage644

def code (rows : Nat) : ComputeKernel :=
  let vmul_38_ptr : RegionName := "vmul_38"
  let vmul_42_ptr : RegionName := "vmul_42"
  let vadd_14_ptr : RegionName := "vadd_14"
  triton {
    r122_z = tl.arange($(rows))
    r122_value = (tl.load($(vmul_38_ptr) + ((((r122_z / $(32768)) % $(2)) * $(32768)) + (((r122_z / $(256)) % $(128)) * $(256)) + (r122_z % $(256))), dtype=tl.float32) + tl.load($(vmul_42_ptr) + ((((r122_z / $(32768)) % $(2)) * $(32768)) + (((r122_z / $(256)) % $(128)) * $(256)) + (r122_z % $(256))), dtype=tl.float32))
    r122_value = r122_value.to(tl.float32)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(vadd_14_ptr) + r122_z, r122_value)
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
    (read0 : 65536 ≤ b "vmul_38") (read1 : 65536 ≤ b "vmul_42") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vadd_14") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 644).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 644).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage644

namespace Stage649

def code (rows : Nat) : ComputeKernel :=
  let vadd_14_ptr : RegionName := "vadd_14"
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.load($(vadd_14_ptr) + ((((r123_z / $(32768)) % $(2)) * $(32768)) + (((r123_z / $(256)) % $(128)) * $(256)) + (r123_z % $(256))), dtype=tl.float32)
    r123_value = r123_value.to(tl.bfloat16)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(vto_copy_27_ptr) + r123_z, r123_value)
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
    (read0 : 65536 ≤ b "vadd_14") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vto_copy_27") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 649).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 649).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage649

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense
