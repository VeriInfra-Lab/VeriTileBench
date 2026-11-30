import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Forward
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

def widthOriginal27 (rows : Nat) : ComputeKernel :=
  let vsub_1_ptr : RegionName := "vsub_1"
  let vadd_1_ptr : RegionName := "vadd_1"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = tl.where((r27_z % $(8)) < $(4), tl.load($(vsub_1_ptr) + ((((r27_z / $(1024)) % $(2)) * $(512)) + (((r27_z / $(8)) % $(128)) * $(4)) + (((r27_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(vadd_1_ptr) + ((((r27_z / $(1024)) % $(2)) * $(512)) + (((r27_z / $(8)) % $(128)) * $(4)) + (((r27_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r27_value = r27_value.to(tl.bfloat16)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(vcat_4_ptr) + r27_z, r27_value)
  }

theorem widthOriginal27_exact : widthOriginal27 2048=original27 := rfl

def runOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1024≤b "vsub_1") (read1 : 1024≤b "vadd_1") (fit : rows≤2048) (out : rows≤b "vcat_4") :
    Safety.traceSafeList (model rest) b (widthOriginal27 rows).surfaceBody s := by
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_4" ∨ rows ≤ i) :
    (runOriginal27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal27]
  exact DenseRoundtrip.dense_frame rows "vcat_4" _ _ r i outside

#axiomsClean safeOriginal27
#axiomsClean frameOriginal27


end
end VeriTile.Triton.FP.MLARotary.Forward
