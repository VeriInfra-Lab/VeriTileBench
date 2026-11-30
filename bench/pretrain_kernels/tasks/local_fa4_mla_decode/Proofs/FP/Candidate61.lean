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

def widthCandidate61 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vcat_ptr) + ((((z / $(4096)) % $(4)) * $(4096)) + (((z / $(512)) % $(8)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate61_exact : widthCandidate61 16384=candidate61 := rfl

def runCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate61 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 16384≤b "candidate_vcat") (fit : rows≤16384) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate61 rows).surfaceBody s := by
  simp [widthCandidate61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (rows ≤ i)) :
    (runCandidate61 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate61]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean widthCandidate61_exact
#axiomsClean safeCandidate61
#axiomsClean frameCandidate61
end
end VeriTile.Triton.FP.FA4MLA.Decode
