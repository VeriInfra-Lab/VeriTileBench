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

def widthCandidate39 (rows : Nat) : ComputeKernel :=
  let candidate_vmax_5_index_ptr : RegionName := "candidate_vmax_5_index"
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vscatter_1_ptr : RegionName := "candidate_vscatter_1"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = tl.broadcast_to(tl.load($(candidate_vadd_8_ptr) + ((((r39_z / $(1024)) % $(96)) * $(1024)) + (r39_z % $(1024))), dtype=tl.float32), [$(rows)])
    for r39_lane in range($(1)) {
      r39_value = tl.where(tl.load($(candidate_vmax_5_index_ptr) + ((r39_z / $(1024)) % $(96)), dtype=tl.int64) == tl.cast((r39_z % $(1024)), tl.int64), tl.load($(candidate_vadd_7_ptr) + ((r39_z / $(1024)) % $(96)), dtype=tl.float32), r39_value)
    }
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(candidate_vscatter_1_ptr) + r39_z, r39_value)
  }

theorem widthCandidate39_exact : widthCandidate39 98304=candidate39 := rfl

def runCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vadd_8") (read1 : 96≤b "candidate_vmax_5_index") (read2 : 96≤b "candidate_vadd_7") (fit : rows≤98304) (out : rows≤b "candidate_vscatter_1") :
    Safety.traceSafeList (model rest) b (widthCandidate39 rows).surfaceBody s := by
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vscatter_1" ∨ rows ≤ i) :
    (runCandidate39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate39]
  exact DenseRoundtrip.dense_frame rows "candidate_vscatter_1" _ _ r i outside

#axiomsClean widthCandidate39_exact
#axiomsClean safeCandidate39
#axiomsClean frameCandidate39
end
end VeriTile.Triton.FP.ChunkedLM.DX
