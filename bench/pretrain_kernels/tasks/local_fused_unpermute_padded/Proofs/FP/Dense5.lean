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

def widthCandidate31 (rows : Nat) : ComputeKernel :=
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r31_z = tl.arange($(rows))
    r31_value = (tl.load($(candidate_vwhere_4_ptr) + ((((r31_z / $(262144)) % $(256)) * $(262144)) + (((r31_z / $(2048)) % $(128)) * $(2048)) + (r31_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vto_copy_7_ptr) + ((((r31_z / $(262144)) % $(256)) * $(128)) + ((r31_z / $(2048)) % $(128))), dtype=tl.float32))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(candidate_vmul_1_ptr) + r31_z, r31_value)
  }

theorem widthCandidate31_exact : widthCandidate31 67108864=stageCandidate31 := rfl

def runCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate31 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_1" ∨ rows ≤ i) :
    (runCandidate31 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate31]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_1" _ _ r i outside

#axiomsClean frameCandidate31

def widthCandidate32 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r32_z = tl.arange($(rows))
    r32_lane = tl.arange($(128))
    r32_value = tl.sum(tl.load($(candidate_vmul_1_ptr) + ((((r32_z[:, None] / $(2048)) % $(256)) * $(262144)) + (r32_lane[None, :] * $(2048)) + (r32_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(candidate_vsum_3_ptr) + r32_z, r32_value)
  }

theorem widthCandidate32_exact : widthCandidate32 524288=stageCandidate32 := rfl

def runCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_3" ∨ rows ≤ i) :
    (runCandidate32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate32]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_3" _ _ r i outside

#axiomsClean frameCandidate32

def widthCandidate33 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = tl.load($(candidate_vsum_3_ptr) + ((((r33_z / $(2048)) % $(256)) * $(2048)) + (r33_z % $(2048))), dtype=tl.float32)
    r33_value = r33_value.to(tl.bfloat16)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(candidate_vto_copy_8_ptr) + r33_z, r33_value)
  }

theorem widthCandidate33_exact : widthCandidate33 524288=stageCandidate33 := rfl

def runCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_8" ∨ rows ≤ i) :
    (runCandidate33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate33]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_8" _ _ r i outside

#axiomsClean frameCandidate33

def widthCandidate34 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vto_copy_8_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate34_exact : widthCandidate34 524288=stageCandidate34 := rfl

def runCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate34 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate34 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate34]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean frameCandidate34

end
end VeriTile.Triton.FP.FusedUnpermutePair
