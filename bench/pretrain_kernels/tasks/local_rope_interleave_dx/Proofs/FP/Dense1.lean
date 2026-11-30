import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

def widthOriginal4 (rows : Nat) : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = (tl.load($(vreciprocal_ptr) + r4_z, dtype=tl.float32) * 1.0)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(vmul_ptr) + r4_z, r4_value)
  }

theorem widthOriginal4_exact : widthOriginal4 64=stageOriginal4 := rfl

def runOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vreciprocal") (fit : rows≤64) (out : rows≤b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal4 rows).surfaceBody s := by
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal4 in
theorem traceOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 64≤b "vreciprocal") (fit : rows≤64) (out : rows≤b "vmul") :
    ∃ t, Trace (model rest) b (widthOriginal4 rows).surfaceBody s t := by
  let t := runOriginal4 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal4 rest rows s b src0 fit out⟩⟩

#axiomsClean traceOriginal4

def widthOriginal5 (rows : Nat) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.toReal(tl.cast(r5_z, tl.int64))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vto_copy_2_ptr) + r5_z, r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 128=stageOriginal5 := rfl

def runOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (out : rows≤b "vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthOriginal5 rows).surfaceBody s := by
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    exact i.isLt.trans_le out


attribute [local irreducible] runOriginal5 in
theorem traceOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (out : rows≤b "vto_copy_2") :
    ∃ t, Trace (model rest) b (widthOriginal5 rows).surfaceBody s t := by
  let t := runOriginal5 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal5 rest rows s b  out⟩⟩

#axiomsClean traceOriginal5

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vcat_1_ptr : RegionName := "vcat_1"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.where((r7_z % $(128)) < $(64), tl.load($(vbmm_ptr) + (((((r7_z % $(128)) - $(0)) % $(64)) * $(128)) + ((r7_z / $(128)) % $(128))), dtype=tl.float32), tl.load($(vbmm_ptr) + (((((r7_z % $(128)) - $(64)) % $(64)) * $(128)) + ((r7_z / $(128)) % $(128))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vcat_1_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 16384=stageOriginal7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vbmm") (src1 : 8192≤b "vbmm") (out : rows≤b "vcat_1") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal7 in
theorem traceOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 8192≤b "vbmm") (src1 : 8192≤b "vbmm") (out : rows≤b "vcat_1") :
    ∃ t, Trace (model rest) b (widthOriginal7 rows).surfaceBody s t := by
  let t := runOriginal7 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal7 rest rows s b src0 src1 out⟩⟩

#axiomsClean traceOriginal7

def widthOriginal8 (rows : Nat) : ComputeKernel :=
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcos_ptr : RegionName := "vcos"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = tl.cos(tl.load($(vcat_1_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vcos_ptr) + r8_z, r8_value)
  }

theorem widthOriginal8_exact : widthOriginal8 16384=stageOriginal8 := rfl

def runOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,dotModel,dotScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rfl

theorem safeOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 16384≤b "vcat_1") (out : rows≤b "vcos") :
    Safety.traceSafeList (model rest) b (widthOriginal8 rows).surfaceBody s := by
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


attribute [local irreducible] runOriginal8 in
theorem traceOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 16384≤b "vcat_1") (out : rows≤b "vcos") :
    ∃ t, Trace (model rest) b (widthOriginal8 rows).surfaceBody s t := by
  let t := runOriginal8 rest rows s
  exact ⟨t.val,⟨t.property,safeOriginal8 rest rows s b src0 out⟩⟩

#axiomsClean traceOriginal8

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
