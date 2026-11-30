import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate64 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r64_z = tl.arange($(rows))
    r64_value = tl.load($(candidate_vcat_2_ptr) + ((((r64_z / $(192)) % $(128)) * $(1536)) + (((r64_z / $(24576)) % $(8)) * $(192)) + (r64_z % $(192)) + $(196608)), dtype=tl.bfloat16)
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(rows)])
    tl.store($(candidate_vto_copy_23_ptr) + r64_z, r64_value)
  }

theorem widthCandidate64_exact : widthCandidate64 196608=candidate64 := rfl

def runCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate64 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 393216≤b "candidate_vcat_2") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_23") :
    Safety.traceSafeList (model rest) b (widthCandidate64 rows).surfaceBody s := by
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_23" ∨ rows ≤ i) :
    (runCandidate64 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate64]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_23" _ _ r i outside

#axiomsClean widthCandidate64_exact
#axiomsClean safeCandidate64
#axiomsClean frameCandidate64
end
end VeriTile.Triton.FP.NonAbsorbWideScore
