import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def widthCandidate21 (rows : Nat) : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.load($(candidate_vindex_ptr) + ((((r21_z / $(262144)) % $(256)) * $(262144)) + (((r21_z / $(2048)) % $(128)) * $(2048)) + (r21_z % $(2048))), dtype=tl.bfloat16)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(candidate_vto_copy_6_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 67108864=stageCandidate21 := rfl

def runCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_6" ∨ rows ≤ i) :
    (runCandidate21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate21]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_6" _ _ r i outside

#axiomsClean frameCandidate21

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r22_z / $(262144)) % $(256)) * $(128)) + ((r22_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_6_ptr) + ((((r22_z / $(262144)) % $(256)) * $(262144)) + (((r22_z / $(2048)) % $(128)) * $(2048)) + (r22_z % $(2048))), dtype=tl.float32), 0.0)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(candidate_vwhere_3_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 67108864=stageCandidate22 := rfl

def runCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vwhere_3" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact DenseRoundtrip.dense_frame rows "candidate_vwhere_3" _ _ r i outside

#axiomsClean frameCandidate22

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r23_z = tl.arange($(rows))
    r23_lane = tl.arange($(128))
    r23_value = tl.sum(tl.load($(candidate_vwhere_3_ptr) + ((((r23_z[:, None] / $(2048)) % $(256)) * $(262144)) + (r23_lane[None, :] * $(2048)) + (r23_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vsum_3_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 524288=stageCandidate23 := rfl

def runCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_3" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_3" _ _ r i outside

#axiomsClean frameCandidate23

def widthCandidate24 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r24_z = tl.arange($(rows))
    r24_value = tl.load($(candidate_vsum_3_ptr) + ((((r24_z / $(2048)) % $(256)) * $(2048)) + (r24_z % $(2048))), dtype=tl.float32)
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(candidate_vto_copy_7_ptr) + r24_z, r24_value)
  }

theorem widthCandidate24_exact : widthCandidate24 524288=stageCandidate24 := rfl

def runCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_7" ∨ rows ≤ i) :
    (runCandidate24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate24]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_7" _ _ r i outside

#axiomsClean frameCandidate24

end
end VeriTile.Triton.FP.FusedPermutePair
