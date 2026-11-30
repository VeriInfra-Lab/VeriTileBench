import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

def widthOriginal13 (rows : Nat) : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.load($(vmul_4_ptr) + ((((r13_z / $(128)) % $(128)) * $(128)) + (r13_z % $(128))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vto_copy_4_ptr) + r13_z, r13_value)
  }

theorem widthOriginal13_exact : widthOriginal13 16384=stageOriginal13 := rfl

def runOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 16384≤b "vmul_4") (out : rows≤b "vto_copy_4") :
    Safety.traceSafeList (model rest) b (widthOriginal13 rows).surfaceBody s := by
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    first
    | omega
    | split <;> omega
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal13 in
theorem traceOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 16384≤b "vmul_4") (out : rows≤b "vto_copy_4") :
    ∃ t, Trace (model rest) b (widthOriginal13 rows).surfaceBody s t := by
  let t := runOriginal13 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal13 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal13

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vmul_13_ptr : RegionName := "vmul_13"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(input0_ptr) + ((((r14_z / $(131072)) % $(2)) * $(262144)) + (((r14_z / $(8192)) % $(16)) * $(16384)) + (((r14_z / $(64)) % $(128)) * $(128)) + (r14_z % $(64)) + $(64)), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r14_z / $(64)) % $(128)) * $(128)) + (r14_z % $(64))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vmul_13_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 262144=stageOriginal14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_4") (out : rows≤b "vmul_13") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    first
    | omega
    | split <;> omega
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src1
    first
    | omega
    | split <;> omega
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal14 in
theorem traceOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_4") (out : rows≤b "vmul_13") :
    ∃ t, Trace (model rest) b (widthOriginal14 rows).surfaceBody s t := by
  let t := runOriginal14 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal14 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal14

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_14_ptr : RegionName := "vmul_14"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(input0_ptr) + ((((r15_z / $(131072)) % $(2)) * $(262144)) + (((r15_z / $(8192)) % $(16)) * $(16384)) + (((r15_z / $(64)) % $(128)) * $(128)) + (r15_z % $(64)) + $(64)), dtype=tl.bfloat16) * tl.load($(vto_copy_3_ptr) + ((((r15_z / $(64)) % $(128)) * $(128)) + (r15_z % $(64))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vmul_14_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 262144=stageOriginal15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_3") (out : rows≤b "vmul_14") :
    Safety.traceSafeList (model rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    first
    | omega
    | split <;> omega
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src1
    first
    | omega
    | split <;> omega
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal15 in
theorem traceOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_3") (out : rows≤b "vmul_14") :
    ∃ t, Trace (model rest) b (widthOriginal15 rows).surfaceBody s t := by
  let t := runOriginal15 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal15 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal15

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = -tl.load($(input0_ptr) + ((((r16_z / $(131072)) % $(2)) * $(262144)) + (((r16_z / $(8192)) % $(16)) * $(16384)) + (((r16_z / $(64)) % $(128)) * $(128)) + (r16_z % $(64))), dtype=tl.bfloat16)
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vneg_ptr) + r16_z, r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 262144=stageOriginal16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (out : rows≤b "vneg") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    first
    | omega
    | split <;> omega
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal16 in
theorem traceOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (out : rows≤b "vneg") :
    ∃ t, Trace (model rest) b (widthOriginal16 rows).surfaceBody s t := by
  let t := runOriginal16 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal16 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal16

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
