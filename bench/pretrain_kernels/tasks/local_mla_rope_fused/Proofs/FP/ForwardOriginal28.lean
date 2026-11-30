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

def widthOriginal28 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_5_ptr : RegionName := "vcat_5"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = tl.where((r28_z % $(24)) < $(16), tl.load($(input0_ptr) + ((((r28_z / $(36864)) % $(2)) * $(36864)) + (((r28_z / $(3072)) % $(12)) * $(3072)) + (((r28_z / $(24)) % $(128)) * $(24)) + (((r28_z % $(24)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.load($(vcat_3_ptr) + ((((r28_z / $(36864)) % $(2)) * $(12288)) + (((r28_z / $(3072)) % $(12)) * $(1024)) + (((r28_z / $(24)) % $(128)) * $(8)) + (((r28_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r28_value = r28_value.to(tl.bfloat16)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(vcat_5_ptr) + r28_z, r28_value)
  }

theorem widthOriginal28_exact : widthOriginal28 73728=original28 := rfl

def runOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 73728≤b "input0") (read1 : 24576≤b "vcat_3") (fit : rows≤73728) (out : rows≤b "vcat_5") :
    Safety.traceSafeList (model rest) b (widthOriginal28 rows).surfaceBody s := by
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_5" ∨ rows ≤ i) :
    (runOriginal28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal28]
  exact DenseRoundtrip.dense_frame rows "vcat_5" _ _ r i outside

#axiomsClean safeOriginal28
#axiomsClean frameOriginal28


end
end VeriTile.Triton.FP.MLARotary.Forward
