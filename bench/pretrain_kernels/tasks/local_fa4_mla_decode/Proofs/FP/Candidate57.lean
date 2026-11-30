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

def widthCandidate57 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_3_ptr : RegionName := "candidate_vmasked_fill_3"
  let candidate_vsoftmax_3_ptr : RegionName := "candidate_vsoftmax_3"
  triton {
    r57_z = tl.arange($(rows))
    r57_lane = tl.arange($(256))
    r57_row_values = tl.load($(candidate_vmasked_fill_3_ptr) + ((((r57_z[:, None] / $(256)) % $(8)) * $(256)) + (r57_lane[None, :] % $(256))), dtype=tl.float32)
    r57_maximum = tl.max(r57_row_values, axis=1, keep_dims=true)
    r57_weights = tl.exp(r57_row_values - r57_maximum)
    r57_total = tl.sum(r57_weights, axis=1)
    r57_maximum = tl.max(r57_row_values, axis=1)
    r57_value = tl.exp(tl.load($(candidate_vmasked_fill_3_ptr) + ((((r57_z / $(256)) % $(8)) * $(256)) + (r57_z % $(256))), dtype=tl.float32) - r57_maximum) / r57_total
    r57_value = r57_value.to(tl.float32)
    r57_value = tl.broadcast_to(r57_value, [$(rows)])
    tl.store($(candidate_vsoftmax_3_ptr) + r57_z, r57_value)
  }

theorem widthCandidate57_exact : widthCandidate57 2048=candidate57 := rfl

def runCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate57 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 2048≤b "candidate_vmasked_fill_3") (fit : rows≤2048) (out : rows≤b "candidate_vsoftmax_3") :
    Safety.traceSafeList (model rest) b (widthCandidate57 rows).surfaceBody s := by
  simp [widthCandidate57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vsoftmax_3") (rows ≤ i)) :
    (runCandidate57 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate57]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_3" _ _ r i outside

#axiomsClean widthCandidate57_exact
#axiomsClean safeCandidate57
#axiomsClean frameCandidate57
end
end VeriTile.Triton.FP.FA4MLA.Decode
