import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate68 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  triton {
    r72_z = tl.arange($(rows))
    r72_value = (tl.cast(r72_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r72_value = tl.broadcast_to(r72_value, [$(rows)])
    tl.store($(candidate_vadd_7_ptr) + r72_z, r72_value)
  }

theorem widthCandidate68_exact : (widthCandidate68 128).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 369).take 4 := rfl

def runCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate68 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "candidate_vadd_7") :
    Safety.traceSafeList (model rest) b (widthCandidate68 rows).surfaceBody s := by
  simp [widthCandidate68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out

theorem frameCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_7" ∨ rows ≤ i) :
    (runCandidate68 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate68]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_7" _ _ r i outside

#axiomsClean widthCandidate68_exact
#axiomsClean safeCandidate68
#axiomsClean frameCandidate68
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
