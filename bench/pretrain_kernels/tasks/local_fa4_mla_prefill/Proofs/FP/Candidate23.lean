import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.cast(r23_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vadd_3_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 128=candidate23 := rfl

def runCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "candidate_vadd_3") :
    Safety.traceSafeList (model rest) b (widthCandidate23 rows).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out

theorem frameCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vadd_3") (rows ≤ i)) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_3" _ _ r i outside

#axiomsClean widthCandidate23_exact
#axiomsClean safeCandidate23
#axiomsClean frameCandidate23
end
end VeriTile.Triton.FP.FA4MLA.Prefill
