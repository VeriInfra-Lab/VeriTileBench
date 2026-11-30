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

def widthCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r6_z / $(128)) % $(256)) * $(128)) + (r6_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vto_copy_8_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 32768=stageCandidate6 := rfl

def runCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_8" ∨ rows ≤ i) :
    (runCandidate6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_8" _ _ r i outside

#axiomsClean frameCandidate6

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vto_copy_7")
    (output : rows≤b "candidate_vto_copy_8") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vto_copy_7"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate6

def widthCandidate8 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(candidate_vsum_3_ptr) + r8_z, dtype=tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vadd_2_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 128=stageCandidate8 := rfl

def runCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_2" ∨ rows ≤ i) :
    (runCandidate8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate8]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_2" _ _ r i outside

#axiomsClean frameCandidate8

theorem safeCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "candidate_vsum_3") (inputRows : rows≤128)
    (output : rows≤b "candidate_vadd_2") :
    Safety.traceSafeList (model rest) b (widthCandidate8 rows).surfaceBody s := by
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "candidate_vsum_3"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate8

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vsub_3_ptr : RegionName := "candidate_vsub_3"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(candidate_vadd_2_ptr) + r9_z, dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vsub_3_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 128=stageCandidate9 := rfl

def runCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsub_3" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vsub_3" _ _ r i outside

#axiomsClean frameCandidate9

theorem safeCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "candidate_vadd_2") (inputRows : rows≤128)
    (output : rows≤b "candidate_vsub_3") :
    Safety.traceSafeList (model rest) b (widthCandidate9 rows).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "candidate_vadd_2"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate9

def widthCandidate10 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_3_ptr : RegionName := "candidate_vsub_3"
  let candidate_vfloor_divide_1_ptr : RegionName := "candidate_vfloor_divide_1"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = (tl.load($(candidate_vsub_3_ptr) + r10_z, dtype=tl.int64) / tl.full([], $(16), dtype=tl.int64))
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vfloor_divide_1_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 128=stageCandidate10 := rfl

def runCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vfloor_divide_1" ∨ rows ≤ i) :
    (runCandidate10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate10]
  exact DenseRoundtrip.dense_frame rows "candidate_vfloor_divide_1" _ _ r i outside

#axiomsClean frameCandidate10

theorem safeCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 128≤b "candidate_vsub_3") (inputRows : rows≤128)
    (output : rows≤b "candidate_vfloor_divide_1") :
    Safety.traceSafeList (model rest) b (widthCandidate10 rows).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val < b "candidate_vsub_3"
    exact i.isLt.trans_le (inputRows.trans cap0)
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate10

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
