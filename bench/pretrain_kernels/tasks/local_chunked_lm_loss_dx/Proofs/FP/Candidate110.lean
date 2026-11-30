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

def widthCandidate110 (rows : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vneg_18_ptr : RegionName := "candidate_vneg_18"
  let candidate_vgather_11_ptr : RegionName := "candidate_vgather_11"
  triton {
    r110_z = tl.arange($(rows))
    r110_value = tl.load($(candidate_vneg_18_ptr) + ((r110_z * $(1024)) + (tl.load($(parameter1_ptr) + (r110_z + $(192)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r110_value = r110_value.to(tl.float32)
    r110_value = tl.broadcast_to(r110_value, [$(rows)])
    tl.store($(candidate_vgather_11_ptr) + r110_z, r110_value)
  }

theorem widthCandidate110_exact : widthCandidate110 96=candidate110 := rfl

def runCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate110 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "candidate_vneg_18") (read1 : 320≤b "parameter1") (fit : rows≤96) (out : rows≤b "candidate_vgather_11") :
    Safety.traceSafeList (model rest) b (widthCandidate110 rows).surfaceBody s := by
  simp [widthCandidate110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgather_11" ∨ rows ≤ i) :
    (runCandidate110 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate110]
  exact DenseRoundtrip.dense_frame rows "candidate_vgather_11" _ _ r i outside

#axiomsClean widthCandidate110_exact
#axiomsClean safeCandidate110
#axiomsClean frameCandidate110
end
end VeriTile.Triton.FP.ChunkedLM.DX
