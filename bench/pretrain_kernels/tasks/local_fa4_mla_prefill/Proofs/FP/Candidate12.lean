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

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_ptr : RegionName := "candidate_vmasked_fill"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  triton {
    r12_z = tl.arange($(rows))
    r12_lane = tl.arange($(128))
    r12_row_values = tl.load($(candidate_vmasked_fill_ptr) + ((((r12_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r12_z[:, None] / $(128)) % $(128)) * $(128)) + (r12_lane[None, :] % $(128))), dtype=tl.float32)
    r12_maximum = tl.max(r12_row_values, axis=1, keep_dims=true)
    r12_weights = tl.exp(r12_row_values - r12_maximum)
    r12_total = tl.sum(r12_weights, axis=1)
    r12_maximum = tl.max(r12_row_values, axis=1)
    r12_value = tl.exp(tl.load($(candidate_vmasked_fill_ptr) + ((((r12_z / $(16384)) % $(8)) * $(16384)) + (((r12_z / $(128)) % $(128)) * $(128)) + (r12_z % $(128))), dtype=tl.float32) - r12_maximum) / r12_total
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vsoftmax_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 131072=candidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 131072≤b "candidate_vmasked_fill") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vsoftmax") (rows ≤ i)) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r i outside

#axiomsClean widthCandidate12_exact
#axiomsClean safeCandidate12
#axiomsClean frameCandidate12
end
end VeriTile.Triton.FP.FA4MLA.Prefill
