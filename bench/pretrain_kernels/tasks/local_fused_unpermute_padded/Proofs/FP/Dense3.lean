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

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r22_z / $(128)) % $(256)) * $(128)) + (r22_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_ptr) + ((((r22_z / $(128)) % $(256)) * $(128)) + (r22_z % $(128))), dtype=tl.int64), tl.full([], $(2176), dtype=tl.int64))
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(candidate_vwhere_1_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 32768=stageCandidate22 := rfl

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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vwhere_1" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact DenseRoundtrip.dense_frame rows "candidate_vwhere_1" _ _ r i outside

#axiomsClean frameCandidate22

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r23_z / $(262144)) % $(256)) * $(128)) + ((r23_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_1_ptr) + ((((r23_z / $(262144)) % $(256)) * $(2048)) + (r23_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vwhere_2_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 67108864=stageCandidate23 := rfl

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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vwhere_2" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vwhere_2" _ _ r i outside

#axiomsClean frameCandidate23

def widthCandidate25 (rows : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(candidate_vwhere_ptr) + ((((r25_z / $(128)) % $(256)) * $(128)) + (r25_z % $(128))), dtype=tl.int64) >= tl.full([], $(0), dtype=tl.int64))
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(candidate_vge_ptr) + r25_z, r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 32768=stageCandidate25 := rfl

def runCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate25 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vge" ∨ rows ≤ i) :
    (runCandidate25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate25]
  exact DenseRoundtrip.dense_frame rows "candidate_vge" _ _ r i outside

#axiomsClean frameCandidate25

def widthCandidate26 (rows : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = tl.maximum(tl.load($(candidate_vwhere_ptr) + ((((r26_z / $(128)) % $(256)) * $(128)) + (r26_z % $(128))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(candidate_vclamp_min_ptr) + r26_z, r26_value)
  }

theorem widthCandidate26_exact : widthCandidate26 32768=stageCandidate26 := rfl

def runCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem frameCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vclamp_min" ∨ rows ≤ i) :
    (runCandidate26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate26]
  exact DenseRoundtrip.dense_frame rows "candidate_vclamp_min" _ _ r i outside

#axiomsClean frameCandidate26

end
end VeriTile.Triton.FP.FusedUnpermutePair
