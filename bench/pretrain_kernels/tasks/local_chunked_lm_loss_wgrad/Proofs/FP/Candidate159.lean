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

def widthCandidate159 (rows : Nat) : ComputeKernel :=
  let candidate_vmax_8_index_ptr : RegionName := "candidate_vmax_8_index"
  let candidate_vscatter_6_ptr : RegionName := "candidate_vscatter_6"
  let candidate_vgather_15_ptr : RegionName := "candidate_vgather_15"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = tl.load($(candidate_vscatter_6_ptr) + ((r159_z * $(1024)) + (tl.load($(candidate_vmax_8_index_ptr) + r159_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r159_value = r159_value.to(tl.float32)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(candidate_vgather_15_ptr) + r159_z, r159_value)
  }

theorem widthCandidate159_exact : widthCandidate159 32=candidate159 := rfl

def runCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate159 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 32768≤b "candidate_vscatter_6") (read1 : 32≤b "candidate_vmax_8_index") (fit : rows≤32) (out : rows≤b "candidate_vgather_15") :
    Safety.traceSafeList (model rest) b (widthCandidate159 rows).surfaceBody s := by
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgather_15" ∨ rows ≤ i) :
    (runCandidate159 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate159]
  exact DenseRoundtrip.dense_frame rows "candidate_vgather_15" _ _ r i outside

#axiomsClean widthCandidate159_exact
#axiomsClean safeCandidate159
#axiomsClean frameCandidate159
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
