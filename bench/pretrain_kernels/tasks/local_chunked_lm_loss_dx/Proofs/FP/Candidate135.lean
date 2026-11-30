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

def widthCandidate135 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vsum_20_ptr : RegionName := "candidate_vsum_20"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  triton {
    r135_z = tl.arange($(1))
    r135_value = (tl.load($(candidate_vsum_20_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r135_value = r135_value.to(tl.float32)
    r135_value = tl.broadcast_to(r135_value, [$(1)])
    tl.store($(candidate_vmul_21_ptr) + r135_z, r135_value)
  }

theorem widthCandidate135_exact : widthCandidate135 1=candidate135 := rfl

def runCandidate135 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate135 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate135,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate135 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1≤b "candidate_vsum_20") (read1 : 1≤b "candidate_vto_copy_5") (fit : rows≤1) (out : 1≤b "candidate_vmul_21") :
    Safety.traceSafeList (model rest) b (widthCandidate135 rows).surfaceBody s := by
  simp [widthCandidate135,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate135 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_21" ∨ 1 ≤ i) :
    (runCandidate135 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate135]
  have misses : r ≠ "candidate_vmul_21" ∨ ∀ j : TileIndex [1], j ∈ TileShape.allIndices [1] → i ≠ 0 := by
    rcases outside with h | h
    · exact Or.inl h
    · exact Or.inr (fun _ _ => by omega)
  first
  | exact State.scatter_frame "candidate_vmul_21" (fun (_ : TileIndex [1]) => 0) _ _ r i misses _
  | exact DenseRoundtrip.dense_frame 1 "candidate_vmul_21" _ _ r i outside

#axiomsClean widthCandidate135_exact
#axiomsClean safeCandidate135
#axiomsClean frameCandidate135
end
end VeriTile.Triton.FP.ChunkedLM.DX
