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

def widthCandidate56 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vsum_14_ptr : RegionName := "candidate_vsum_14"
  triton {
    r56_z = tl.arange($(1))
    r56_lane = tl.arange($(96))
    r56_value = tl.sum(tl.load($(candidate_vmul_10_ptr) + r56_lane[None, :], dtype=tl.float32), axis=1)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(1)])
    tl.store($(candidate_vsum_14_ptr) + r56_z, r56_value)
  }

theorem widthCandidate56_exact : widthCandidate56 1=candidate56 := rfl

def runCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate56 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 96≤b "candidate_vmul_10") (fit : rows≤1) (out : 1≤b "candidate_vsum_14") :
    Safety.traceSafeList (model rest) b (widthCandidate56 rows).surfaceBody s := by
  simp [widthCandidate56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (Nat.zero_lt_succ 0).trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_14" ∨ 1 ≤ i) :
    (runCandidate56 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate56]
  have misses : r ≠ "candidate_vsum_14" ∨ ∀ j : TileIndex [1], j ∈ TileShape.allIndices [1] → i ≠ 0 := by
    rcases outside with h | h
    · exact Or.inl h
    · exact Or.inr (fun _ _ => by omega)
  first
  | exact State.scatter_frame "candidate_vsum_14" (fun (_ : TileIndex [1]) => 0) _ _ r i misses _
  | exact DenseRoundtrip.dense_frame 1 "candidate_vsum_14" _ _ r i outside

#axiomsClean widthCandidate56_exact
#axiomsClean safeCandidate56
#axiomsClean frameCandidate56
end
end VeriTile.Triton.FP.ChunkedLM.DX
