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

def widthCandidate48 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  triton {
    r48_z = tl.arange($(rows))
    r48_value = tl.load($(input2_ptr) + ((((r48_z / $(512)) % $(8)) * $(512)) + (r48_z % $(512)) + $(12288)), dtype=tl.bfloat16)
    r48_value = r48_value.to(tl.float32)
    r48_value = tl.broadcast_to(r48_value, [$(rows)])
    tl.store($(candidate_vto_copy_17_ptr) + r48_z, r48_value)
  }

theorem widthCandidate48_exact : widthCandidate48 4096=candidate48 := rfl

def runCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate48 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 16384≤b "input2") (fit : rows≤4096) (out : rows≤b "candidate_vto_copy_17") :
    Safety.traceSafeList (model rest) b (widthCandidate48 rows).surfaceBody s := by
  simp [widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vto_copy_17") (rows ≤ i)) :
    (runCandidate48 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate48]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_17" _ _ r i outside

#axiomsClean widthCandidate48_exact
#axiomsClean safeCandidate48
#axiomsClean frameCandidate48
end
end VeriTile.Triton.FP.FA4MLA.Decode
