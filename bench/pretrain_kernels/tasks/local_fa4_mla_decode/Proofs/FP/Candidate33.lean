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

def widthCandidate33 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_12_ptr : RegionName := "candidate_vto_copy_12"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = tl.load($(input2_ptr) + ((((r33_z / $(512)) % $(8)) * $(512)) + (r33_z % $(512)) + $(8192)), dtype=tl.bfloat16)
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(candidate_vto_copy_12_ptr) + r33_z, r33_value)
  }

theorem widthCandidate33_exact : widthCandidate33 4096=candidate33 := rfl

def runCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 16384≤b "input2") (fit : rows≤4096) (out : rows≤b "candidate_vto_copy_12") :
    Safety.traceSafeList (model rest) b (widthCandidate33 rows).surfaceBody s := by
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vto_copy_12") (rows ≤ i)) :
    (runCandidate33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate33]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_12" _ _ r i outside

#axiomsClean widthCandidate33_exact
#axiomsClean safeCandidate33
#axiomsClean frameCandidate33
end
end VeriTile.Triton.FP.FA4MLA.Decode
