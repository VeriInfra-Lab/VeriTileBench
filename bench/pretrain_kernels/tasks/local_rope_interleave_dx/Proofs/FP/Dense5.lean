import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.where((((r21_z % $(128)) >= $(1)) & ((r21_z % $(128)) < $(128)) & (((r21_z % $(128)) - $(1)) % $(2) == $(0))), tl.load($(vadd_2_ptr) + ((((r21_z / $(262144)) % $(2)) * $(131072)) + (((r21_z / $(16384)) % $(16)) * $(8192)) + (((r21_z / $(128)) % $(128)) * $(64)) + ((((r21_z % $(128)) - $(1)) / $(2)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vslice_backward_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 524288=stageOriginal21 := rfl

def runOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vadd_2") (out : rows≤b "vslice_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal21 rows).surfaceBody s := by
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal21 in
theorem traceOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vadd_2") (out : rows≤b "vslice_backward") :
    ∃ t, Trace (model rest) b (widthOriginal21 rows).surfaceBody s t := by
  let t := runOriginal21 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal21 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal21

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where((((r22_z % $(128)) >= $(0)) & ((r22_z % $(128)) < $(128)) & (((r22_z % $(128)) - $(0)) % $(2) == $(0))), tl.load($(vadd_3_ptr) + ((((r22_z / $(262144)) % $(2)) * $(131072)) + (((r22_z / $(16384)) % $(16)) * $(8192)) + (((r22_z / $(128)) % $(128)) * $(64)) + ((((r22_z % $(128)) - $(0)) / $(2)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 524288=stageOriginal22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vadd_3") (out : rows≤b "vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal22 in
theorem traceOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vadd_3") (out : rows≤b "vslice_backward_1") :
    ∃ t, Trace (model rest) b (widthOriginal22 rows).surfaceBody s t := by
  let t := runOriginal22 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal22 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal22

def widthOriginal23 (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(vslice_backward_ptr) + ((((r23_z / $(262144)) % $(2)) * $(262144)) + (((r23_z / $(16384)) % $(16)) * $(16384)) + (((r23_z / $(128)) % $(128)) * $(128)) + (r23_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r23_z / $(262144)) % $(2)) * $(262144)) + (((r23_z / $(16384)) % $(16)) * $(16384)) + (((r23_z / $(128)) % $(128)) * $(128)) + (r23_z % $(128))), dtype=tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vadd_4_ptr) + r23_z, r23_value)
  }

theorem widthOriginal23_exact : widthOriginal23 524288=stageOriginal23 := rfl

def runOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "vslice_backward") (src1 : 524288≤b "vslice_backward_1") (out : rows≤b "vadd_4") :
    Safety.traceSafeList (model rest) b (widthOriginal23 rows).surfaceBody s := by
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal23 in
theorem traceOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "vslice_backward") (src1 : 524288≤b "vslice_backward_1") (out : rows≤b "vadd_4") :
    ∃ t, Trace (model rest) b (widthOriginal23 rows).surfaceBody s t := by
  let t := runOriginal23 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal23 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal23

def widthOriginal24 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vadd_4_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(16384)) % $(16)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal24_exact : widthOriginal24 524288=stageOriginal24 := rfl

def runOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "vadd_4") (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal24 rows).surfaceBody s := by
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal24 in
theorem traceOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "vadd_4") (out : rows≤b "out") :
    ∃ t, Trace (model rest) b (widthOriginal24 rows).surfaceBody s t := by
  let t := runOriginal24 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal24 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal24

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
