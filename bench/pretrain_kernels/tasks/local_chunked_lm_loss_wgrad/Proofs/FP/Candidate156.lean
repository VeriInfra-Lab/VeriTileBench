import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model sum_fp32 sum_real max_fp32 max_real indexed_max argmax compare_lt)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate156 (rows : Nat) : ComputeKernel :=
  let candidate_vscatter_add_3_ptr : RegionName := "candidate_vscatter_add_3"
  let candidate_vgather_14_ptr : RegionName := "candidate_vgather_14"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = (tl.load($(candidate_vscatter_add_3_ptr) + r156_z, dtype=tl.float32) + tl.load($(candidate_vgather_14_ptr) + r156_z, dtype=tl.float32))
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(candidate_vadd_23_ptr) + r156_z, r156_value)
  }

theorem widthCandidate156_exact : widthCandidate156 32=candidate156 := rfl

def runCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate156 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 32≤b "candidate_vscatter_add_3") (read1 : 32≤b "candidate_vgather_14") (fit : rows≤32) (out : rows≤b "candidate_vadd_23") :
    Safety.traceSafeList (model rest) b (widthCandidate156 rows).surfaceBody s := by
  simp [widthCandidate156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_23" ∨ rows ≤ i) :
    (runCandidate156 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate156]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_23" _ _ r i outside

#axiomsClean widthCandidate156_exact
#axiomsClean safeCandidate156
#axiomsClean frameCandidate156
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
