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

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let vcumsum_3_ptr : RegionName := "vcumsum_3"
  let vsub_5_ptr : RegionName := "vsub_5"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(vcumsum_3_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vsub_5_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 32768=stageOriginal14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsub_5" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vsub_5" _ _ r i outside

#axiomsClean frameOriginal14

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vcumsum_3")
    (output : rows≤b "vsub_5") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "vcumsum_3"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal14

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let vsub_4_ptr : RegionName := "vsub_4"
  let vsub_5_ptr : RegionName := "vsub_5"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(vsub_5_ptr) + ((((r15_z / $(128)) % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int64) + tl.load($(vsub_4_ptr) + (r15_z % $(128)), dtype=tl.int64))
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vadd_3_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 32768=stageOriginal15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_3" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vadd_3" _ _ r i outside

#axiomsClean frameOriginal15

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vsub_5") (cap1 : 128≤b "vsub_4")
    (output : rows≤b "vadd_3") :
    Safety.traceSafeList (model rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "vsub_5"
    omega
  · intro i
    change i.val%128 < b "vsub_4"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal15

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vadd_3_ptr : RegionName := "vadd_3"
  let vwhere_4_ptr : RegionName := "vwhere_4"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.where(tl.load($(vscatter_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int1), tl.load($(vadd_3_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vwhere_4_ptr) + r16_z, r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 32768=stageOriginal16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vwhere_4" ∨ rows ≤ i) :
    (runOriginal16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal16]
  exact DenseRoundtrip.dense_frame rows "vwhere_4" _ _ r i outside

#axiomsClean frameOriginal16

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vscatter") (cap1 : 32768≤b "vadd_3")
    (output : rows≤b "vwhere_4") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    change i.val/128%256*128+i.val%128 < b "vadd_3"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal16

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vwhere_4_ptr : RegionName := "vwhere_4"
  let veq_ptr : RegionName := "veq"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.cast(((r17_z / $(32768)) % $(1856)), tl.int64) == tl.load($(vwhere_4_ptr) + (((((r17_z % $(32768)) / $(128)) % $(256)) * $(128)) + ((r17_z % $(32768)) % $(128))), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(veq_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 60817408=stageOriginal17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"veq" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "veq" _ _ r i outside

#axiomsClean frameOriginal17

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vwhere_4")
    (output : rows≤b "veq") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change (i.val%32768)/128%256*128+i.val%128 < b "vwhere_4"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal17

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
