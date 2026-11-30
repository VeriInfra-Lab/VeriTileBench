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

def widthCandidate151 (rows : Nat) : ComputeKernel :=
  let candidate_vneg_22_ptr : RegionName := "candidate_vneg_22"
  let candidate_vsum_21_ptr : RegionName := "candidate_vsum_21"
  triton {
    r151_z = tl.arange($(rows))
    r151_lane = tl.arange($(1024))
    r151_value = tl.sum(tl.load($(candidate_vneg_22_ptr) + ((r151_z[:, None] * $(1024)) + r151_lane[None, :]), dtype=tl.float32), axis=1)
    r151_value = r151_value.to(tl.float32)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(candidate_vsum_21_ptr) + r151_z, r151_value)
  }

theorem widthCandidate151_exact : widthCandidate151 32=candidate151 := rfl

def runCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate151 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 32768≤b "candidate_vneg_22") (fit : rows≤32) (out : rows≤b "candidate_vsum_21") :
    Safety.traceSafeList (model rest) b (widthCandidate151 rows).surfaceBody s := by
  simp [widthCandidate151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_21" ∨ rows ≤ i) :
    (runCandidate151 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate151]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_21" _ _ r i outside

#axiomsClean widthCandidate151_exact
#axiomsClean safeCandidate151
#axiomsClean frameCandidate151
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
