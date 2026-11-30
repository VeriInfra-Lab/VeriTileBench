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

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where((((r22_z % $(8)) >= $(0)) & ((r22_z % $(8)) < $(8)) & (((r22_z % $(8)) - $(0)) % $(2) == $(0))), tl.load($(vadd_3_ptr) + ((((r22_z / $(12288)) % $(2)) * $(6144)) + (((r22_z / $(1024)) % $(12)) * $(512)) + (((r22_z / $(8)) % $(128)) * $(4)) + ((((r22_z % $(8)) - $(0)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 24576=original22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 12288≤b "vadd_3") (fit : rows≤24576) (out : rows≤b "vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_1" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_1" _ _ r i outside

#axiomsClean safeOriginal22
#axiomsClean frameOriginal22


end
end VeriTile.Triton.FP.MLARotary.QueryGradient
