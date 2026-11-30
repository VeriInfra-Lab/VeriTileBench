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

def widthCandidate39 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(candidate_vadd_5_ptr) + $(0), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(candidate_vsub_2_ptr) + r39_z, r39_value)
  }

theorem widthCandidate39_exact : widthCandidate39 1=candidate39 := rfl

def runCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1≤b "candidate_vadd_5") (fit : rows≤1) (out : rows≤b "candidate_vsub_2") :
    Safety.traceSafeList (model rest) b (widthCandidate39 rows).surfaceBody s := by
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vsub_2") (rows ≤ i)) :
    (runCandidate39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate39]
  exact DenseRoundtrip.dense_frame rows "candidate_vsub_2" _ _ r i outside

#axiomsClean widthCandidate39_exact
#axiomsClean safeCandidate39
#axiomsClean frameCandidate39
end
end VeriTile.Triton.FP.FA4MLA.Decode
