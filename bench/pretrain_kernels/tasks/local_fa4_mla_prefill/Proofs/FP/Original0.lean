import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input2_ptr : RegionName := "input2"
  let vcat_ptr : RegionName := "vcat"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.where((r0_z % $(576)) < $(64), tl.load($(input0_ptr) + ((((r0_z / $(589824)) % $(2)) * $(65536)) + (((r0_z / $(4608)) % $(128)) * $(512)) + (((r0_z / $(576)) % $(8)) * $(64)) + (((r0_z % $(576)) - $(0)) % $(64))), dtype=tl.bfloat16), tl.load($(input2_ptr) + ((((r0_z / $(589824)) % $(2)) * $(524288)) + (((r0_z / $(4608)) % $(128)) * $(4096)) + (((r0_z / $(576)) % $(8)) * $(512)) + (((r0_z % $(576)) - $(64)) % $(512))), dtype=tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vcat_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 1179648=original0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 131072≤b "input0") (read1 : 1048576≤b "input2") (fit : rows≤1179648) (out : rows≤b "vcat") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vcat") (rows ≤ i)) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0]
  exact DenseRoundtrip.dense_frame rows "vcat" _ _ r i outside

#axiomsClean widthOriginal0_exact
#axiomsClean safeOriginal0
#axiomsClean frameOriginal0
end
end VeriTile.Triton.FP.FA4MLA.Prefill
