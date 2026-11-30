import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let input3_ptr : RegionName := "input3"
  let vcat_1_ptr : RegionName := "vcat_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.where((r1_z % $(576)) < $(64), tl.load($(input1_ptr) + ((((r1_z / $(147456)) % $(4)) * $(16384)) + (((r1_z / $(576)) % $(256)) * $(64)) + (((r1_z % $(576)) - $(0)) % $(64))), dtype=tl.bfloat16), tl.load($(input3_ptr) + ((((r1_z / $(147456)) % $(4)) * $(131072)) + (((r1_z / $(576)) % $(256)) * $(512)) + (((r1_z % $(576)) - $(64)) % $(512))), dtype=tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vcat_1_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 589824=original1 := rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 65536≤b "input1") (read1 : 524288≤b "input3") (fit : rows≤589824) (out : rows≤b "vcat_1") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vcat_1") (rows ≤ i)) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame rows "vcat_1" _ _ r i outside

#axiomsClean widthOriginal1_exact
#axiomsClean safeOriginal1
#axiomsClean frameOriginal1
end
end VeriTile.Triton.FP.FA4MLA.Decode
