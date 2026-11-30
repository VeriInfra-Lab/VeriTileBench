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

def widthOriginal23 (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(vslice_backward_ptr) + ((((r23_z / $(12288)) % $(2)) * $(12288)) + (((r23_z / $(1024)) % $(12)) * $(1024)) + (((r23_z / $(8)) % $(128)) * $(8)) + (r23_z % $(8))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r23_z / $(12288)) % $(2)) * $(12288)) + (((r23_z / $(1024)) % $(12)) * $(1024)) + (((r23_z / $(8)) % $(128)) * $(8)) + (r23_z % $(8))), dtype=tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vadd_4_ptr) + r23_z, r23_value)
  }

theorem widthOriginal23_exact : widthOriginal23 24576=original23 := rfl

def runOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 24576≤b "vslice_backward") (read1 : 24576≤b "vslice_backward_1") (fit : rows≤24576) (out : rows≤b "vadd_4") :
    Safety.traceSafeList (model rest) b (widthOriginal23 rows).surfaceBody s := by
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_4" ∨ rows ≤ i) :
    (runOriginal23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal23]
  exact DenseRoundtrip.dense_frame rows "vadd_4" _ _ r i outside

#axiomsClean safeOriginal23
#axiomsClean frameOriginal23


end
end VeriTile.Triton.FP.MLARotary.QueryGradient
