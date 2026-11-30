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

def widthCandidate152 (rows : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  let candidate_vadd_24_ptr : RegionName := "candidate_vadd_24"
  let candidate_vscatter_6_ptr : RegionName := "candidate_vscatter_6"
  triton {
    r152_z = tl.arange($(rows))
    r152_value = tl.broadcast_to(tl.load($(candidate_vadd_24_ptr) + ((((r152_z / $(1024)) % $(32)) * $(1024)) + (r152_z % $(1024))), dtype=tl.float32), [$(rows)])
    for r152_lane in range($(1)) {
      r152_value = tl.where(tl.load($(parameter1_ptr) + (((((r152_z / $(1024)) % $(32)) + r152_lane) % $(32)) + $(288)), dtype=tl.int64) == tl.cast((r152_z % $(1024)), tl.int64), tl.load($(candidate_vadd_23_ptr) + ((r152_z / $(1024)) % $(32)), dtype=tl.float32), r152_value)
    }
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(rows)])
    tl.store($(candidate_vscatter_6_ptr) + r152_z, r152_value)
  }

theorem widthCandidate152_exact : widthCandidate152 32768=candidate152 := rfl

def runCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate152 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 32768≤b "candidate_vadd_24") (read1 : 320≤b "parameter1") (read2 : 32≤b "candidate_vadd_23") (fit : rows≤32768) (out : rows≤b "candidate_vscatter_6") :
    Safety.traceSafeList (model rest) b (widthCandidate152 rows).surfaceBody s := by
  simp [widthCandidate152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vscatter_6" ∨ rows ≤ i) :
    (runCandidate152 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate152]
  exact DenseRoundtrip.dense_frame rows "candidate_vscatter_6" _ _ r i outside

#axiomsClean widthCandidate152_exact
#axiomsClean safeCandidate152
#axiomsClean frameCandidate152
end
end VeriTile.Triton.FP.ChunkedLM.DX
