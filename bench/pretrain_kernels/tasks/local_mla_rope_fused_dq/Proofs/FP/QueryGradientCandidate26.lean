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

def widthCandidate26 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = (tl.load($(candidate_vslice_backward_2_ptr) + ((((r26_z / $(576)) % $(128)) * $(576)) + (((r26_z / $(288)) % $(2)) * $(288)) + (((r26_z / $(24)) % $(12)) * $(24)) + (r26_z % $(24))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_3_ptr) + ((((r26_z / $(576)) % $(128)) * $(576)) + (((r26_z / $(288)) % $(2)) * $(288)) + (((r26_z / $(24)) % $(12)) * $(24)) + (r26_z % $(24))), dtype=tl.bfloat16))
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(candidate_vadd_5_ptr) + r26_z, r26_value)
  }

theorem widthCandidate26_exact : widthCandidate26 73728=candidate26 := rfl

def runCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 73728≤b "candidate_vslice_backward_2") (read1 : 73728≤b "candidate_vslice_backward_3") (fit : rows≤73728) (out : rows≤b "candidate_vadd_5") :
    Safety.traceSafeList (model rest) b (widthCandidate26 rows).surfaceBody s := by
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_5" ∨ rows ≤ i) :
    (runCandidate26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate26]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_5" _ _ r i outside

#axiomsClean safeCandidate26
#axiomsClean frameCandidate26


end
end VeriTile.Triton.FP.MLARotary.QueryGradient
