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

def widthOriginal8 (rows : Nat) : ComputeKernel :=
  let vsub_3_ptr : RegionName := "vsub_3"
  let vfloor_divide_1_ptr : RegionName := "vfloor_divide_1"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(vsub_3_ptr) + r8_z, dtype=tl.int64) / tl.full([], $(16), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vfloor_divide_1_ptr) + r8_z, r8_value)
  }

theorem widthOriginal8_exact : widthOriginal8 128=stageOriginal8 := rfl

def runOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vfloor_divide_1" ∨ rows ≤ i) :
    (runOriginal8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal8]
  exact DenseRoundtrip.dense_frame rows "vfloor_divide_1" _ _ r i outside

#axiomsClean frameOriginal8

theorem safeOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "vsub_3") (inputRows : rows≤128)
    (output : rows≤b "vfloor_divide_1") :
    Safety.traceSafeList (model rest) b (widthOriginal8 rows).surfaceBody s := by
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "vsub_3"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal8

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vfloor_divide_1_ptr : RegionName := "vfloor_divide_1"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(vfloor_divide_1_ptr) + r9_z, dtype=tl.int64) * tl.full([], $(16), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vmul_1_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 128=stageOriginal9 := rfl

def runOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_1" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vmul_1" _ _ r i outside

#axiomsClean frameOriginal9

theorem safeOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "vfloor_divide_1") (inputRows : rows≤128)
    (output : rows≤b "vmul_1") :
    Safety.traceSafeList (model rest) b (widthOriginal9 rows).surfaceBody s := by
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "vfloor_divide_1"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal9

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vcumsum_2_ptr : RegionName := "vcumsum_2"
  let vsub_4_ptr : RegionName := "vsub_4"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = (tl.load($(vcumsum_2_ptr) + r11_z, dtype=tl.int64) - tl.load($(vmul_1_ptr) + r11_z, dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vsub_4_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 128=stageOriginal11 := rfl

def runOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsub_4" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact DenseRoundtrip.dense_frame rows "vsub_4" _ _ r i outside

#axiomsClean frameOriginal11

theorem safeOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "vcumsum_2") (cap1 : 128≤b "vmul_1") (inputRows : rows≤128)
    (output : rows≤b "vsub_4") :
    Safety.traceSafeList (model rest) b (widthOriginal11 rows).surfaceBody s := by
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "vcumsum_2"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    change i.val < b "vmul_1"
    exact i.isLt.trans_le (inputRows.trans cap1)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal11

def widthOriginal12 (rows : Nat) : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = tl.where(tl.load($(vscatter_ptr) + ((((r12_z / $(128)) % $(256)) * $(128)) + (r12_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(vto_copy_7_ptr) + r12_z, r12_value)
  }

theorem widthOriginal12_exact : widthOriginal12 32768=stageOriginal12 := rfl

def runOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_7" ∨ rows ≤ i) :
    (runOriginal12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal12]
  exact DenseRoundtrip.dense_frame rows "vto_copy_7" _ _ r i outside

#axiomsClean frameOriginal12

theorem safeOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "vscatter")
    (output : rows≤b "vto_copy_7") :
    Safety.traceSafeList (model rest) b (widthOriginal12 rows).surfaceBody s := by
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeOriginal12

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
