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

def widthCandidate42 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  let candidate_vslice_scatter_ptr : RegionName := "candidate_vslice_scatter"
  triton {
    r42_z = tl.arange($(rows))
    r42_value = tl.where(((((r42_z / $(64)) % $(320)) >= $(0)) & (((r42_z / $(64)) % $(320)) < $(96)) & ((((r42_z / $(64)) % $(320)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vmm_5_ptr) + ((((((r42_z / $(64)) % $(320)) - $(0)) % $(96)) * $(64)) + (r42_z % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r42_value = r42_value.to(tl.bfloat16)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_ptr) + r42_z, r42_value)
  }

theorem widthCandidate42_exact : widthCandidate42 20480=candidate42 := rfl

def runCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate42 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 6144≤b "candidate_vmm_5") (fit : rows≤20480) (out : rows≤b "candidate_vslice_scatter") :
    Safety.traceSafeList (model rest) b (widthCandidate42 rows).surfaceBody s := by
  simp [widthCandidate42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate42 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter" ∨ rows ≤ i) :
    (runCandidate42 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate42]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter" _ _ r i outside

#axiomsClean widthCandidate42_exact
#axiomsClean safeCandidate42
#axiomsClean frameCandidate42
end
end VeriTile.Triton.FP.ChunkedLM.DX
