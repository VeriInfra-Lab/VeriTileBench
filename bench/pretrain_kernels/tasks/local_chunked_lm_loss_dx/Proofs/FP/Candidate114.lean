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

def widthCandidate114 (rows : Nat) : ComputeKernel :=
  let candidate_vmax_7_index_ptr : RegionName := "candidate_vmax_7_index"
  let candidate_vscatter_4_ptr : RegionName := "candidate_vscatter_4"
  let candidate_vgather_12_ptr : RegionName := "candidate_vgather_12"
  triton {
    r114_z = tl.arange($(rows))
    r114_value = tl.load($(candidate_vscatter_4_ptr) + ((r114_z * $(1024)) + (tl.load($(candidate_vmax_7_index_ptr) + r114_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r114_value = r114_value.to(tl.float32)
    r114_value = tl.broadcast_to(r114_value, [$(rows)])
    tl.store($(candidate_vgather_12_ptr) + r114_z, r114_value)
  }

theorem widthCandidate114_exact : widthCandidate114 96=candidate114 := rfl

def runCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate114 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vscatter_4") (read1 : 96≤b "candidate_vmax_7_index") (fit : rows≤96) (out : rows≤b "candidate_vgather_12") :
    Safety.traceSafeList (model rest) b (widthCandidate114 rows).surfaceBody s := by
  simp [widthCandidate114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgather_12" ∨ rows ≤ i) :
    (runCandidate114 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate114]
  exact DenseRoundtrip.dense_frame rows "candidate_vgather_12" _ _ r i outside

#axiomsClean widthCandidate114_exact
#axiomsClean safeCandidate114
#axiomsClean frameCandidate114
end
end VeriTile.Triton.FP.ChunkedLM.DX
