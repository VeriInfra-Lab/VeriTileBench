import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OneIteration
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM.WGrad (range_single signed_range_single range_single_safe signed_range_single_safe)
open VeriTile.Triton.FP.ChunkedLM (model sum_fp32 sum_real max_fp32 max_real indexed_max argmax compare_lt)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate78 (rows : Nat) : ComputeKernel :=
  let candidate_vmax_6_index_ptr : RegionName := "candidate_vmax_6_index"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  let candidate_vscatter_3_ptr : RegionName := "candidate_vscatter_3"
  triton {
    r78_z = tl.arange($(rows))
    r78_value = tl.broadcast_to(tl.load($(candidate_vadd_14_ptr) + ((((r78_z / $(1024)) % $(96)) * $(1024)) + (r78_z % $(1024))), dtype=tl.float32), [$(rows)])
    for r78_lane in range($(1)) {
      r78_value = tl.where(tl.load($(candidate_vmax_6_index_ptr) + ((r78_z / $(1024)) % $(96)), dtype=tl.int64) == tl.cast((r78_z % $(1024)), tl.int64), tl.load($(candidate_vadd_13_ptr) + ((r78_z / $(1024)) % $(96)), dtype=tl.float32), r78_value)
    }
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(candidate_vscatter_3_ptr) + r78_z, r78_value)
  }

theorem widthCandidate78_exact : widthCandidate78 98304=candidate78 := rfl

def runCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate78 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vadd_14") (read1 : 96≤b "candidate_vmax_6_index") (read2 : 96≤b "candidate_vadd_13") (fit : rows≤98304) (out : rows≤b "candidate_vscatter_3") :
    Safety.traceSafeList (model rest) b (widthCandidate78 rows).surfaceBody s := by
  simp [widthCandidate78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,range_single_safe,signed_range_single_safe]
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
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vscatter_3" ∨ rows ≤ i) :
    (runCandidate78 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate78]
  exact DenseRoundtrip.dense_frame rows "candidate_vscatter_3" _ _ r i outside

#axiomsClean widthCandidate78_exact
#axiomsClean safeCandidate78
#axiomsClean frameCandidate78
end
end VeriTile.Triton.FP.ChunkedLM.DX
