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

def widthCandidate43 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  triton {
    r43_z = tl.arange($(rows))
    r43_value = (tl.load($(candidate_vmm_2_ptr) + ((((r43_z / $(4096)) % $(2)) * $(40960)) + (((r43_z / $(32)) % $(128)) * $(320)) + ((r43_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r43_value = r43_value.to(tl.bfloat16)
    r43_value = tl.broadcast_to(r43_value, [$(rows)])
    tl.store($(candidate_vmul_16_ptr) + r43_z, r43_value)
  }

theorem widthCandidate43_exact : widthCandidate43 8192=candidate43 := rfl

def runCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate43 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 81920≤b "candidate_vmm_2") (fit : rows≤8192) (out : rows≤b "candidate_vmul_16") :
    Safety.traceSafeList (model rest) b (widthCandidate43 rows).surfaceBody s := by
  simp [widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_16" ∨ rows ≤ i) :
    (runCandidate43 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate43]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_16" _ _ r i outside

#axiomsClean widthCandidate43_exact
#axiomsClean safeCandidate43
#axiomsClean frameCandidate43
end
end VeriTile.Triton.FP.NonAbsorbWideScore
