import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate42 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vsoftmax_2_ptr : RegionName := "candidate_vsoftmax_2"
  triton {
    r42_z = tl.arange($(rows))
    r42_lane = tl.arange($(256))
    r42_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r42_z[:, None] / $(256)) % $(8)) * $(256)) + (r42_lane[None, :] % $(256))), dtype=tl.float32)
    r42_maximum = tl.max(r42_row_values, axis=1, keep_dims=true)
    r42_weights = tl.exp(r42_row_values - r42_maximum)
    r42_total = tl.sum(r42_weights, axis=1)
    r42_maximum = tl.max(r42_row_values, axis=1)
    r42_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r42_z / $(256)) % $(8)) * $(256)) + (r42_z % $(256))), dtype=tl.float32) - r42_maximum) / r42_total
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(candidate_vsoftmax_2_ptr) + r42_z, r42_value)
  }

theorem widthCandidate42_exact : widthCandidate42 2048=candidate42 := rfl

def runCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate42 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 2048≤b "candidate_vmasked_fill_2") (fit : rows≤2048) (out : rows≤b "candidate_vsoftmax_2") :
    Safety.traceSafeList (model rest) b (widthCandidate42 rows).surfaceBody s := by
  simp [widthCandidate42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vsoftmax_2") (rows ≤ i)) :
    (runCandidate42 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate42]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_2" _ _ r i outside

#axiomsClean widthCandidate42_exact
#axiomsClean safeCandidate42
#axiomsClean frameCandidate42
end
end VeriTile.Triton.FP.FA4MLA.Decode
