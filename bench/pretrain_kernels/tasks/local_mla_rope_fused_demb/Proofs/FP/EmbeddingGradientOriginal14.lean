import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingSum
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r14_z = tl.arange($(rows))
    r14_lane = tl.arange($(12))
    r14_value = tl.sum(tl.load($(input0_ptr) + ((((r14_z[:, None] / $(1024)) % $(2)) * $(98304)) + (r14_lane[None, :] * $(8192)) + (((r14_z[:, None] / $(8)) % $(128)) * $(64)) + (r14_z[:, None] % $(8)) + $(40)), dtype=tl.bfloat16), axis=1)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 2048=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model (withBf16Sums rest)) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supportsSum]
  try rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 196608≤b "input0") (fit : rows≤2048) (out : rows≤b "vsum_1") :
    Safety.traceSafeList (model (withBf16Sums rest)) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supportsSum,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_1" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vsum_1" _ _ r i outside

#axiomsClean safeOriginal14
#axiomsClean frameOriginal14


end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
