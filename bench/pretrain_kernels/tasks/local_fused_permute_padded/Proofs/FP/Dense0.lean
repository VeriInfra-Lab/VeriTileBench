import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermuteProbabilityPair (signedRemainder)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices TileShape.boolCount32

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.load($(input0_ptr) + ((((r3_z / $(2048)) % $(256)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float64)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vto_copy_5_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 524288=stageOriginal3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_5" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vto_copy_5" _ _ r i outside

#axiomsClean frameOriginal3

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "input0")
    (output : rows≤b "vto_copy_5") :
    Safety.traceSafeList (model rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048 < b "input0"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal3

def widthOriginal4 (rows : Nat) : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = tl.where(tl.load($(vscatter_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(vto_copy_6_ptr) + r4_z, r4_value)
  }

theorem widthOriginal4_exact : widthOriginal4 32768=stageOriginal4 := rfl

def runOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_6" ∨ rows ≤ i) :
    (runOriginal4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal4]
  exact DenseRoundtrip.dense_frame rows "vto_copy_6" _ _ r i outside

#axiomsClean frameOriginal4

theorem safeOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vscatter")
    (output : rows≤b "vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthOriginal4 rows).surfaceBody s := by
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "vscatter"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal4

def widthOriginal6 (rows : Nat) : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(vsum_3_ptr) + r6_z, dtype=tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r6_z, r6_value)
  }

theorem widthOriginal6_exact : widthOriginal6 128=stageOriginal6 := rfl

def runOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_2" ∨ rows ≤ i) :
    (runOriginal6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal6]
  exact DenseRoundtrip.dense_frame rows "vadd_2" _ _ r i outside

#axiomsClean frameOriginal6

theorem safeOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "vsum_3") (inputRows : rows≤128)
    (output : rows≤b "vadd_2") :
    Safety.traceSafeList (model rest) b (widthOriginal6 rows).surfaceBody s := by
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "vsum_3"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal6

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vsub_3_ptr : RegionName := "vsub_3"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(vadd_2_ptr) + r7_z, dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vsub_3_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 128=stageOriginal7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsub_3" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact DenseRoundtrip.dense_frame rows "vsub_3" _ _ r i outside

#axiomsClean frameOriginal7

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "vadd_2") (inputRows : rows≤128)
    (output : rows≤b "vsub_3") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "vadd_2"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal7

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
