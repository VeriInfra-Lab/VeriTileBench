import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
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

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = tl.where((((r23_z % $(8)) >= $(0)) & ((r23_z % $(8)) < $(8)) & (((r23_z % $(8)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_3_ptr) + ((((r23_z / $(16)) % $(128)) * $(8)) + (((r23_z / $(8)) % $(2)) * $(4)) + ((((r23_z % $(8)) - $(0)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 2048=candidate23 := rfl

def runCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1024≤b "candidate_vadd_3") (fit : rows≤2048) (out : rows≤b "candidate_vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthCandidate23 rows).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_1" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_1" _ _ r i outside

#axiomsClean safeCandidate23
#axiomsClean frameCandidate23


end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
