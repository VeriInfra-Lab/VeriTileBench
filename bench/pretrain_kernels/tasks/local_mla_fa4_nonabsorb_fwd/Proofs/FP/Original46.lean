import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal46 (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmul_16_ptr : RegionName := "vmul_16"
  triton {
    r46_z = tl.arange($(rows))
    r46_value = (tl.load($(vmm_2_ptr) + ((((r46_z / $(4096)) % $(2)) * $(40960)) + (((r46_z / $(32)) % $(128)) * $(320)) + ((r46_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r46_value = r46_value.to(tl.bfloat16)
    r46_value = tl.broadcast_to(r46_value, [$(rows)])
    tl.store($(vmul_16_ptr) + r46_z, r46_value)
  }

theorem widthOriginal46_exact : widthOriginal46 8192=original46 := rfl

def runOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal46 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 81920≤b "vmm_2") (fit : rows≤8192) (out : rows≤b "vmul_16") :
    Safety.traceSafeList (model rest) b (widthOriginal46 rows).surfaceBody s := by
  simp [widthOriginal46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_16" ∨ rows ≤ i) :
    (runOriginal46 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal46]
  exact DenseRoundtrip.dense_frame rows "vmul_16" _ _ r i outside

#axiomsClean widthOriginal46_exact
#axiomsClean safeOriginal46
#axiomsClean frameOriginal46
end
end VeriTile.Triton.FP.NonAbsorbWideScore
