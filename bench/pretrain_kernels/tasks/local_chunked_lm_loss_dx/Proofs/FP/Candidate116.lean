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

def widthCandidate116 (rows : Nat) : ComputeKernel :=
  let candidate_vscatter_4_ptr : RegionName := "candidate_vscatter_4"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(candidate_vscatter_4_ptr) + ((((r116_z / $(1024)) % $(96)) * $(1024)) + (r116_z % $(1024))), dtype=tl.float32) + 0.0)
    r116_value = r116_value.to(tl.float32)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(candidate_vadd_20_ptr) + r116_z, r116_value)
  }

theorem widthCandidate116_exact : widthCandidate116 98304=candidate116 := rfl

def runCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate116 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vscatter_4") (fit : rows≤98304) (out : rows≤b "candidate_vadd_20") :
    Safety.traceSafeList (model rest) b (widthCandidate116 rows).surfaceBody s := by
  simp [widthCandidate116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_20" ∨ rows ≤ i) :
    (runCandidate116 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate116]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_20" _ _ r i outside

#axiomsClean widthCandidate116_exact
#axiomsClean safeCandidate116
#axiomsClean frameCandidate116
end
end VeriTile.Triton.FP.ChunkedLM.DX
