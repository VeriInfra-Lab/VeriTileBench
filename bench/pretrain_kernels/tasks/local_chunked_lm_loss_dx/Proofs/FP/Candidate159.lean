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

def widthCandidate159 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_scatter_2_ptr : RegionName := "candidate_vslice_scatter_2"
  let candidate_vmm_14_ptr : RegionName := "candidate_vmm_14"
  let candidate_vslice_scatter_3_ptr : RegionName := "candidate_vslice_scatter_3"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = tl.where(((((r159_z / $(64)) % $(320)) >= $(288)) & (((r159_z / $(64)) % $(320)) < $(320)) & ((((r159_z / $(64)) % $(320)) - $(288)) % $(1) == $(0))), tl.load($(candidate_vmm_14_ptr) + ((((((r159_z / $(64)) % $(320)) - $(288)) % $(32)) * $(64)) + (r159_z % $(64))), dtype=tl.bfloat16), tl.load($(candidate_vslice_scatter_2_ptr) + ((((r159_z / $(64)) % $(320)) * $(64)) + (r159_z % $(64))), dtype=tl.bfloat16))
    r159_value = r159_value.to(tl.bfloat16)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_3_ptr) + r159_z, r159_value)
  }

theorem widthCandidate159_exact : widthCandidate159 20480=candidate159 := rfl

def runCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate159 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 2048≤b "candidate_vmm_14") (read1 : 20480≤b "candidate_vslice_scatter_2") (fit : rows≤20480) (out : rows≤b "candidate_vslice_scatter_3") :
    Safety.traceSafeList (model rest) b (widthCandidate159 rows).surfaceBody s := by
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter_3" ∨ rows ≤ i) :
    (runCandidate159 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate159]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter_3" _ _ r i outside

#axiomsClean widthCandidate159_exact
#axiomsClean safeCandidate159
#axiomsClean frameCandidate159
end
end VeriTile.Triton.FP.ChunkedLM.DX
