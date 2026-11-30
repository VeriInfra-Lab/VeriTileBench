import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vneg_ptr : RegionName := "vneg"
  let vmul_15_ptr : RegionName := "vmul_15"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vneg_ptr) + ((((r17_z / $(131072)) % $(2)) * $(131072)) + (((r17_z / $(8192)) % $(16)) * $(8192)) + (((r17_z / $(64)) % $(128)) * $(64)) + (r17_z % $(64))), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r17_z / $(64)) % $(128)) * $(128)) + (r17_z % $(64))), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vmul_15_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 262144=stageOriginal17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vneg") (src1 : 16384≤b "vto_copy_4") (out : rows≤b "vmul_15") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal17 in
theorem traceOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vneg") (src1 : 16384≤b "vto_copy_4") (out : rows≤b "vmul_15") :
    ∃ t, Trace (model rest) b (widthOriginal17 rows).surfaceBody s t := by
  let t := runOriginal17 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal17 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal17

def widthOriginal18 (rows : Nat) : ComputeKernel :=
  let vmul_14_ptr : RegionName := "vmul_14"
  let vmul_15_ptr : RegionName := "vmul_15"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = (tl.load($(vmul_14_ptr) + ((((r18_z / $(131072)) % $(2)) * $(131072)) + (((r18_z / $(8192)) % $(16)) * $(8192)) + (((r18_z / $(64)) % $(128)) * $(64)) + (r18_z % $(64))), dtype=tl.bfloat16) + tl.load($(vmul_15_ptr) + ((((r18_z / $(131072)) % $(2)) * $(131072)) + (((r18_z / $(8192)) % $(16)) * $(8192)) + (((r18_z / $(64)) % $(128)) * $(64)) + (r18_z % $(64))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r18_z, r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 262144=stageOriginal18 := rfl

def runOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vmul_14") (src1 : 262144≤b "vmul_15") (out : rows≤b "vadd_2") :
    Safety.traceSafeList (model rest) b (widthOriginal18 rows).surfaceBody s := by
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal18 in
theorem traceOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vmul_14") (src1 : 262144≤b "vmul_15") (out : rows≤b "vadd_2") :
    ∃ t, Trace (model rest) b (widthOriginal18 rows).surfaceBody s t := by
  let t := runOriginal18 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal18 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal18

def widthOriginal19 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_16_ptr : RegionName := "vmul_16"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = (tl.load($(input0_ptr) + ((((r19_z / $(131072)) % $(2)) * $(262144)) + (((r19_z / $(8192)) % $(16)) * $(16384)) + (((r19_z / $(64)) % $(128)) * $(128)) + (r19_z % $(64))), dtype=tl.bfloat16) * tl.load($(vto_copy_3_ptr) + ((((r19_z / $(64)) % $(128)) * $(128)) + (r19_z % $(64))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vmul_16_ptr) + r19_z, r19_value)
  }

theorem widthOriginal19_exact : widthOriginal19 262144=stageOriginal19 := rfl

def runOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_3") (out : rows≤b "vmul_16") :
    Safety.traceSafeList (model rest) b (widthOriginal19 rows).surfaceBody s := by
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal19 in
theorem traceOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (src1 : 16384≤b "vto_copy_3") (out : rows≤b "vmul_16") :
    ∃ t, Trace (model rest) b (widthOriginal19 rows).surfaceBody s t := by
  let t := runOriginal19 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal19 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal19

def widthOriginal20 (rows : Nat) : ComputeKernel :=
  let vmul_13_ptr : RegionName := "vmul_13"
  let vmul_16_ptr : RegionName := "vmul_16"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(vmul_13_ptr) + ((((r20_z / $(131072)) % $(2)) * $(131072)) + (((r20_z / $(8192)) % $(16)) * $(8192)) + (((r20_z / $(64)) % $(128)) * $(64)) + (r20_z % $(64))), dtype=tl.bfloat16) + tl.load($(vmul_16_ptr) + ((((r20_z / $(131072)) % $(2)) * $(131072)) + (((r20_z / $(8192)) % $(16)) * $(8192)) + (((r20_z / $(64)) % $(128)) * $(64)) + (r20_z % $(64))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vadd_3_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 262144=stageOriginal20 := rfl

def runOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vmul_13") (src1 : 262144≤b "vmul_16") (out : rows≤b "vadd_3") :
    Safety.traceSafeList (model rest) b (widthOriginal20 rows).surfaceBody s := by
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal20 in
theorem traceOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vmul_13") (src1 : 262144≤b "vmul_16") (out : rows≤b "vadd_3") :
    ∃ t, Trace (model rest) b (widthOriginal20 rows).surfaceBody s t := by
  let t := runOriginal20 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal20 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal20

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
