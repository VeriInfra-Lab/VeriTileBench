import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model sum_fp32 sum_real max_fp32 max_real indexed_max argmax compare_lt)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate126 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  let candidate_vmm_12_ptr : RegionName := "candidate_vmm_12"
  let candidate_vadd_21_ptr : RegionName := "candidate_vadd_21"
  triton {
    r126_z = tl.arange($(rows))
    r126_value = (tl.load($(candidate_vadd_15_ptr) + ((((r126_z / $(64)) % $(1024)) * $(64)) + (r126_z % $(64))), dtype=tl.float32) + tl.load($(candidate_vmm_12_ptr) + ((((r126_z / $(64)) % $(1024)) * $(64)) + (r126_z % $(64))), dtype=tl.float32))
    r126_value = r126_value.to(tl.float32)
    r126_value = tl.broadcast_to(r126_value, [$(rows)])
    tl.store($(candidate_vadd_21_ptr) + r126_z, r126_value)
  }

theorem widthCandidate126_exact : widthCandidate126 65536=candidate126 := rfl

def runCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate126 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 65536≤b "candidate_vadd_15") (read1 : 65536≤b "candidate_vmm_12") (fit : rows≤65536) (out : rows≤b "candidate_vadd_21") :
    Safety.traceSafeList (model rest) b (widthCandidate126 rows).surfaceBody s := by
  simp [widthCandidate126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_21" ∨ rows ≤ i) :
    (runCandidate126 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate126]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_21" _ _ r i outside

#axiomsClean widthCandidate126_exact
#axiomsClean safeCandidate126
#axiomsClean frameCandidate126
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
