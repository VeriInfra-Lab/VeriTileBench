import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

def widthCandidate27 (rows : Nat) : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = tl.load($(candidate_vscatter_add_ptr) + (((tl.load($(candidate_vclamp_min_ptr) + ((((((r27_z / $(2048)) % $(32768)) / $(128)) % $(256)) * $(128)) + (((r27_z / $(2048)) % $(32768)) % $(128))), dtype=tl.int64) % $(2177)) * $(2048)) + (r27_z % $(2048))), dtype=tl.bfloat16)
    r27_value = r27_value.to(tl.bfloat16)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(candidate_vindex_ptr) + r27_z, r27_value)
  }

theorem widthCandidate27_exact : widthCandidate27 67108864=stageCandidate27 := rfl

def runCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vindex" ∨ rows ≤ i) :
    (runCandidate27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate27]
  exact DenseRoundtrip.dense_frame rows "candidate_vindex" _ _ r i outside

#axiomsClean frameCandidate27

def widthCandidate28 (rows : Nat) : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = tl.load($(candidate_vindex_ptr) + ((((r28_z / $(262144)) % $(256)) * $(262144)) + (((r28_z / $(2048)) % $(128)) * $(2048)) + (r28_z % $(2048))), dtype=tl.bfloat16)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(candidate_vto_copy_6_ptr) + r28_z, r28_value)
  }

theorem widthCandidate28_exact : widthCandidate28 67108864=stageCandidate28 := rfl

def runCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_6" ∨ rows ≤ i) :
    (runCandidate28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate28]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_6" _ _ r i outside

#axiomsClean frameCandidate28

def widthCandidate29 (rows : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    r29_z = tl.arange($(rows))
    r29_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r29_z / $(262144)) % $(256)) * $(128)) + ((r29_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_6_ptr) + ((((r29_z / $(262144)) % $(256)) * $(262144)) + (((r29_z / $(2048)) % $(128)) * $(2048)) + (r29_z % $(2048))), dtype=tl.float32), 0.0)
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(candidate_vwhere_4_ptr) + r29_z, r29_value)
  }

theorem widthCandidate29_exact : widthCandidate29 67108864=stageCandidate29 := rfl

def runCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate29 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vwhere_4" ∨ rows ≤ i) :
    (runCandidate29 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate29]
  exact DenseRoundtrip.dense_frame rows "candidate_vwhere_4" _ _ r i outside

#axiomsClean frameCandidate29

def widthCandidate30 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.load($(candidate_vto_copy_ptr) + ((((r30_z / $(128)) % $(256)) * $(128)) + (r30_z % $(128))), dtype=tl.bfloat16)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(candidate_vto_copy_7_ptr) + r30_z, r30_value)
  }

theorem widthCandidate30_exact : widthCandidate30 32768=stageCandidate30 := rfl

def runCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_7" ∨ rows ≤ i) :
    (runCandidate30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate30]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_7" _ _ r i outside

#axiomsClean frameCandidate30

end
end VeriTile.Triton.FP.FusedUnpermutePair
