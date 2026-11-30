import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate20 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(candidate_vmul_13_ptr) + ((((r20_z / $(96)) % $(128)) * $(96)) + (((r20_z / $(48)) % $(2)) * $(48)) + (((r20_z / $(4)) % $(12)) * $(4)) + (r20_z % $(4))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_16_ptr) + ((((r20_z / $(96)) % $(128)) * $(96)) + (((r20_z / $(48)) % $(2)) * $(48)) + (((r20_z / $(4)) % $(12)) * $(4)) + (r20_z % $(4))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(candidate_vadd_3_ptr) + r20_z, r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 12288=candidate20 := rfl

def runCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 12288≤b "candidate_vmul_13") (read1 : 12288≤b "candidate_vmul_16") (fit : rows≤12288) (out : rows≤b "candidate_vadd_3") :
    Safety.traceSafeList (model rest) b (widthCandidate20 rows).surfaceBody s := by
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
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

theorem frameCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_3" ∨ rows ≤ i) :
    (runCandidate20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate20]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_3" _ _ r i outside

#axiomsClean safeCandidate20
#axiomsClean frameCandidate20


end
end VeriTile.Triton.FP.MLARotary.QueryGradient
