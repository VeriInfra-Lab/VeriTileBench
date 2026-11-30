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

def widthCandidate92 (rows : Nat) : ComputeKernel :=
  let candidate_vexp_8_ptr : RegionName := "candidate_vexp_8"
  let candidate_vsum_16_ptr : RegionName := "candidate_vsum_16"
  triton {
    r92_z = tl.arange($(rows))
    r92_lane = tl.arange($(1024))
    r92_value = tl.sum(tl.load($(candidate_vexp_8_ptr) + ((r92_z[:, None] * $(1024)) + r92_lane[None, :]), dtype=tl.float32), axis=1)
    r92_value = r92_value.to(tl.float32)
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(candidate_vsum_16_ptr) + r92_z, r92_value)
  }

theorem widthCandidate92_exact : widthCandidate92 96=candidate92 := rfl

def runCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate92 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vexp_8") (fit : rows≤96) (out : rows≤b "candidate_vsum_16") :
    Safety.traceSafeList (model rest) b (widthCandidate92 rows).surfaceBody s := by
  simp [widthCandidate92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate92 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_16" ∨ rows ≤ i) :
    (runCandidate92 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate92]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_16" _ _ r i outside

#axiomsClean widthCandidate92_exact
#axiomsClean safeCandidate92
#axiomsClean frameCandidate92
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
