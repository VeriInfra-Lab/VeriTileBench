import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.toReal((tl.cast(r0_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 64=stageOriginal0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal0 in
theorem traceOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (out : rows≤b "vto_copy") :
    ∃ t, Trace (model rest) b (widthOriginal0 rows).surfaceBody s t := by
  let t := runOriginal0 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal0 rest rows s b  out⟩⟩

#axiomsClean traceOriginal0

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = (tl.load($(vto_copy_ptr) + r1_z, dtype=tl.float32) / 128.0)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vdiv_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 64=stageOriginal1 := rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vto_copy") (fit : rows≤64) (out : rows≤b "vdiv") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    exact i.isLt.trans_le fit
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal1 in
theorem traceOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vto_copy") (fit : rows≤64) (out : rows≤b "vdiv") :
    ∃ t, Trace (model rest) b (widthOriginal1 rows).surfaceBody s t := by
  let t := runOriginal1 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal1 rest rows s b src0 fit out⟩⟩

#axiomsClean traceOriginal1

def widthOriginal2 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.extra.cuda.libdevice.pow($(10000), tl.load($(vdiv_ptr) + r2_z, dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r2_z, r2_value)
  }

theorem widthOriginal2_exact : widthOriginal2 64=stageOriginal2 := rfl

def runOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vdiv") (fit : rows≤64) (out : rows≤b "vpow_1") :
    Safety.traceSafeList (model rest) b (widthOriginal2 rows).surfaceBody s := by
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    exact i.isLt.trans_le fit
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal2 in
theorem traceOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vdiv") (fit : rows≤64) (out : rows≤b "vpow_1") :
    ∃ t, Trace (model rest) b (widthOriginal2 rows).surfaceBody s t := by
  let t := runOriginal2 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal2 rest rows s b src0 fit out⟩⟩

#axiomsClean traceOriginal2

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = 1.0 / tl.load($(vpow_1_ptr) + r3_z, dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vreciprocal_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 64=stageOriginal3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vpow_1") (fit : rows≤64) (out : rows≤b "vreciprocal") :
    Safety.traceSafeList (model rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    refine Nat.lt_of_lt_of_le ?_ src0
    exact i.isLt.trans_le fit
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal3 in
theorem traceOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vpow_1") (fit : rows≤64) (out : rows≤b "vreciprocal") :
    ∃ t, Trace (model rest) b (widthOriginal3 rows).surfaceBody s t := by
  let t := runOriginal3 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal3 rest rows s b src0 fit out⟩⟩

#axiomsClean traceOriginal3

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
