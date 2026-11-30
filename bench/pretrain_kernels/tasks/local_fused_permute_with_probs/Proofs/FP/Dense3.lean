import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedWeightedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = tl.load($(candidate_vscatter_add_ptr) + (((tl.load($(candidate_vclamp_min_ptr) + ((((((r23_z / $(2048)) % $(32768)) / $(128)) % $(256)) * $(128)) + (((r23_z / $(2048)) % $(32768)) % $(128))), dtype=tl.int64) % $(1537)) * $(2048)) + (r23_z % $(2048))), dtype=tl.bfloat16)
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vindex_ptr) + r23_z, r23_value)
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vindex" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vindex" _ _ r i outside

#axiomsClean frameCandidate23

def widthCandidate24 (rows : Nat) : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r24_z = tl.arange($(rows))
    r24_value = tl.load($(candidate_vindex_ptr) + ((((r24_z / $(262144)) % $(256)) * $(262144)) + (((r24_z / $(2048)) % $(128)) * $(2048)) + (r24_z % $(2048))), dtype=tl.bfloat16)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(candidate_vto_copy_6_ptr) + r24_z, r24_value)
  }

theorem widthCandidate24_exact : widthCandidate24 67108864=stageCandidate24 := rfl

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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_6" ∨ rows ≤ i) :
    (runCandidate24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate24]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_6" _ _ r i outside

#axiomsClean frameCandidate24

def widthCandidate25 (rows : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r25_z / $(262144)) % $(256)) * $(128)) + ((r25_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_6_ptr) + ((((r25_z / $(262144)) % $(256)) * $(262144)) + (((r25_z / $(2048)) % $(128)) * $(2048)) + (r25_z % $(2048))), dtype=tl.float32), 0.0)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(candidate_vwhere_4_ptr) + r25_z, r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 67108864=stageCandidate25 := rfl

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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vwhere_4" ∨ rows ≤ i) :
    (runCandidate25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate25]
  exact DenseRoundtrip.dense_frame rows "candidate_vwhere_4" _ _ r i outside

#axiomsClean frameCandidate25

def widthCandidate26 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = tl.load($(candidate_vto_copy_ptr) + ((((r26_z / $(128)) % $(256)) * $(128)) + (r26_z % $(128))), dtype=tl.bfloat16)
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(candidate_vto_copy_7_ptr) + r26_z, r26_value)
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_7" ∨ rows ≤ i) :
    (runCandidate26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate26]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_7" _ _ r i outside

#axiomsClean frameCandidate26

end
end VeriTile.Triton.FP.FusedWeightedPair
