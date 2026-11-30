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

def widthOriginal18 (rows : Nat) : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vwhere_5_ptr : RegionName := "vwhere_5"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.where(tl.load($(veq_ptr) + ((((r18_z / $(32768)) % $(1856)) * $(32768)) + (r18_z % $(32768))), dtype=tl.int1), tl.cast((((r18_z % $(32768)) / $(128)) % $(256)), tl.int64), tl.full([], $(0), dtype=tl.int64))
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vwhere_5_ptr) + r18_z, r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 60817408=stageOriginal18 := rfl

def runOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vwhere_5" ∨ rows ≤ i) :
    (runOriginal18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal18]
  exact DenseRoundtrip.dense_frame rows "vwhere_5" _ _ r i outside

#axiomsClean frameOriginal18

theorem safeOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 60817408≤b "veq")
    (output : rows≤b "vwhere_5") :
    Safety.traceSafeList (model rest) b (widthOriginal18 rows).surfaceBody s := by
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/32768%1856*32768+i.val%32768 < b "veq"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal18

def widthOriginal20 (rows : Nat) : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vany_2_ptr : RegionName := "vany_2"
  triton {
    r20_z = tl.arange($(rows))
    r20_lane = tl.arange($(32768))
    r20_value = tl.sum(tl.load($(veq_ptr) + ((r20_z[:, None] * $(32768)) + (r20_lane[None, :] % $(32768))), dtype=tl.int1), axis=1) > $(0)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vany_2_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 1856=stageOriginal20 := rfl

def runOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vany_2" ∨ rows ≤ i) :
    (runOriginal20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal20]
  exact DenseRoundtrip.dense_frame rows "vany_2" _ _ r i outside

#axiomsClean frameOriginal20

theorem safeOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 60817408≤b "veq") (inputRows : rows≤1856)
    (output : rows≤b "vany_2") :
    Safety.traceSafeList (model rest) b (widthOriginal20 rows).surfaceBody s := by
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i j
    change i.val*32768+j.val%32768 < b "veq"
    have lane := j.isLt
    have rowBound := i.isLt
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal20

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vsum_4_ptr : RegionName := "vsum_4"
  let vindex_ptr : RegionName := "vindex"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.load($(vto_copy_5_ptr) + (((tl.load($(vsum_4_ptr) + ((r21_z / $(2048)) % $(1856)), dtype=tl.int64) % $(256)) * $(2048)) + (r21_z % $(2048))), dtype=tl.bfloat16)
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vindex_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 3801088=stageOriginal21 := rfl

def runOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vindex" ∨ rows ≤ i) :
    (runOriginal21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal21]
  exact DenseRoundtrip.dense_frame rows "vindex" _ _ r i outside

#axiomsClean frameOriginal21

theorem safeOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 1856≤b "vsum_4") (cap1 : 524288≤b "vto_copy_5")
    (output : rows≤b "vindex") :
    Safety.traceSafeList (model rest) b (widthOriginal21 rows).surfaceBody s := by
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%1856 < b "vsum_4"
    omega
  · intro i
    change originalGatherIndex s i.val < b "vto_copy_5"
    exact (originalGatherIndex_bound s i.val).trans_le cap1
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal21

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vany_2_ptr : RegionName := "vany_2"
  let vindex_ptr : RegionName := "vindex"
  let vwhere_6_ptr : RegionName := "vwhere_6"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where(tl.load($(vany_2_ptr) + ((r22_z / $(2048)) % $(1856)), dtype=tl.int1), tl.load($(vindex_ptr) + ((((r22_z / $(2048)) % $(1856)) * $(2048)) + (r22_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vwhere_6_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 3801088=stageOriginal22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vwhere_6" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact DenseRoundtrip.dense_frame rows "vwhere_6" _ _ r i outside

#axiomsClean frameOriginal22

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 1856≤b "vany_2") (cap1 : 3801088≤b "vindex")
    (output : rows≤b "vwhere_6") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%1856 < b "vany_2"
    omega
  · intro i
    change i.val/2048%1856*2048+i.val%2048 < b "vindex"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeOriginal22

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
