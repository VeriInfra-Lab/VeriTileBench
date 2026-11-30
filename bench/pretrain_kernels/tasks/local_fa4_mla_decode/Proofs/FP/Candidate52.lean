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

def widthCandidate52 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = (tl.load($(candidate_vadd_6_ptr) + ((((r52_z / $(256)) % $(8)) * $(256)) + (r52_z % $(256))), dtype=tl.float32) * 0.041666666666666664)
    r52_value = r52_value.to(tl.float32)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r52_z, r52_value)
  }

theorem widthCandidate52_exact : widthCandidate52 2048=candidate52 := rfl

def runCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 2048≤b "candidate_vadd_6") (fit : rows≤2048) (out : rows≤b "candidate_vmul_3") :
    Safety.traceSafeList (model rest) b (widthCandidate52 rows).surfaceBody s := by
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vmul_3") (rows ≤ i)) :
    (runCandidate52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate52]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_3" _ _ r i outside

#axiomsClean widthCandidate52_exact
#axiomsClean safeCandidate52
#axiomsClean frameCandidate52
end
end VeriTile.Triton.FP.FA4MLA.Decode
