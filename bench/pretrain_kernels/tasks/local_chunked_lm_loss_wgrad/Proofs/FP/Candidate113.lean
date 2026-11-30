import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OneIteration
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

def widthCandidate113 (rows : Nat) : ComputeKernel :=
  let candidate_vneg_15_ptr : RegionName := "candidate_vneg_15"
  let candidate_vscatter_add_2_ptr : RegionName := "candidate_vscatter_add_2"
  triton {
    r113_z = tl.arange($(rows))
    r113_value = tl.broadcast_to(0.0, [$(rows)])
    for r113_lane in range($(1)) {
      r113_value = tl.where(tl.full([], $(0), dtype=tl.int64) == tl.cast($(0), tl.int64), (r113_value + tl.load($(candidate_vneg_15_ptr) + ((r113_z + r113_lane) % $(96)), dtype=tl.float32)), r113_value)
    }
    r113_value = r113_value.to(tl.float32)
    r113_value = tl.broadcast_to(r113_value, [$(rows)])
    tl.store($(candidate_vscatter_add_2_ptr) + r113_z, r113_value)
  }

theorem widthCandidate113_exact : widthCandidate113 96=candidate113 := rfl

def runCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate113 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 96≤b "candidate_vneg_15") (fit : rows≤96) (out : rows≤b "candidate_vscatter_add_2") :
    Safety.traceSafeList (model rest) b (widthCandidate113 rows).surfaceBody s := by
  simp [widthCandidate113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vscatter_add_2" ∨ rows ≤ i) :
    (runCandidate113 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate113]
  exact DenseRoundtrip.dense_frame rows "candidate_vscatter_add_2" _ _ r i outside

#axiomsClean widthCandidate113_exact
#axiomsClean safeCandidate113
#axiomsClean frameCandidate113
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
