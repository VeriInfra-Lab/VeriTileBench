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

def widthOriginal30 (rows : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vcat_5_ptr : RegionName := "vcat_5"
  let vcat_6_ptr : RegionName := "vcat_6"
  let vcat_7_ptr : RegionName := "vcat_7"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.where((r30_z % $(64)) < $(24), tl.load($(vcat_5_ptr) + ((((r30_z / $(98304)) % $(2)) * $(36864)) + (((r30_z / $(8192)) % $(12)) * $(3072)) + (((r30_z / $(64)) % $(128)) * $(24)) + (((r30_z % $(64)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.where((r30_z % $(64)) < $(48), tl.load($(vcat_6_ptr) + ((((r30_z / $(98304)) % $(2)) * $(36864)) + (((r30_z / $(8192)) % $(12)) * $(3072)) + (((r30_z / $(64)) % $(128)) * $(24)) + (((r30_z % $(64)) - $(24)) % $(24))), dtype=tl.bfloat16), tl.load($(input1_ptr) + ((((r30_z / $(98304)) % $(2)) * $(49152)) + (((r30_z / $(8192)) % $(12)) * $(4096)) + (((r30_z / $(64)) % $(128)) * $(32)) + ((((r30_z % $(64)) - $(48)) + $(16)) % $(32))), dtype=tl.bfloat16)))
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vcat_7_ptr) + r30_z, r30_value)
  }

theorem widthOriginal30_exact : widthOriginal30 196608=original30 := rfl

def runOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 73728≤b "vcat_5") (read1 : 73728≤b "vcat_6") (read2 : 98304≤b "input1") (fit : rows≤196608) (out : rows≤b "vcat_7") :
    Safety.traceSafeList (model rest) b (widthOriginal30 rows).surfaceBody s := by
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_7" ∨ rows ≤ i) :
    (runOriginal30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal30]
  exact DenseRoundtrip.dense_frame rows "vcat_7" _ _ r i outside

#axiomsClean safeOriginal30
#axiomsClean frameOriginal30


end
end VeriTile.Triton.FP.MLARotary.Forward
