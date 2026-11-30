import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate75 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  triton {
    r81_z = tl.arange($(rows))
    r81_value = tl.where(((r81_z / $(2048)) % $(256)) < $(128), tl.load($(candidate_vbmm_3_ptr) + ((((((((r81_z / $(256)) % $(8)) * $(32768)) + ((((r81_z / $(2048)) % $(256)) - $(0)) * $(256)) + (r81_z % $(256))) / $(32768)) % $(8)) * $(32768)) + ((((((r81_z / $(256)) % $(8)) * $(128)) + (((r81_z / $(2048)) % $(256)) - $(0))) % $(128)) * $(256)) + (r81_z % $(256))), dtype=tl.bfloat16), tl.load($(candidate_vbmm_5_ptr) + ((((((((r81_z / $(256)) % $(8)) * $(32768)) + ((((r81_z / $(2048)) % $(256)) - $(128)) * $(256)) + (r81_z % $(256))) / $(32768)) % $(8)) * $(32768)) + ((((((r81_z / $(256)) % $(8)) * $(128)) + (((r81_z / $(2048)) % $(256)) - $(128))) % $(128)) * $(256)) + (r81_z % $(256))), dtype=tl.bfloat16))
    r81_value = r81_value.to(tl.bfloat16)
    r81_value = tl.broadcast_to(r81_value, [$(rows)])
    tl.store($(candidate_vcat_6_ptr) + r81_z, r81_value)
  }

theorem widthCandidate75_exact : (widthCandidate75 524288).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 416).take 5) := rfl

def runCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate75 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 262144≤b "candidate_vbmm_3") (read1 : 262144≤b "candidate_vbmm_5") (fit : rows≤524288) (out : rows≤b "candidate_vcat_6") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate75 rows).surfaceBody s := by
  simp [widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_6" ∨ rows ≤ i) :
    (runCandidate75 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate75]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_6" _ _ r i outside

#axiomsClean widthCandidate75_exact
#axiomsClean safeCandidate75
#axiomsClean frameCandidate75
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
