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

def widthOriginal5 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsoftmax_ptr : RegionName := "vsoftmax"
  triton {
    r5_z = tl.arange($(rows))
    r5_lane = tl.arange($(256))
    r5_row_values = tl.load($(vto_copy_ptr) + ((((r5_z[:, None] / $(2048)) % $(4)) * $(2048)) + (((r5_z[:, None] / $(256)) % $(8)) * $(256)) + (r5_lane[None, :] % $(256))), dtype=tl.float32)
    r5_maximum = tl.max(r5_row_values, axis=1, keep_dims=true)
    r5_weights = tl.exp(r5_row_values - r5_maximum)
    r5_total = tl.sum(r5_weights, axis=1)
    r5_maximum = tl.max(r5_row_values, axis=1)
    r5_value = tl.exp(tl.load($(vto_copy_ptr) + ((((r5_z / $(2048)) % $(4)) * $(2048)) + (((r5_z / $(256)) % $(8)) * $(256)) + (r5_z % $(256))), dtype=tl.float32) - r5_maximum) / r5_total
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vsoftmax_ptr) + r5_z, r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 8192=original5 := rfl

def runOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 8192≤b "vto_copy") (fit : rows≤8192) (out : rows≤b "vsoftmax") :
    Safety.traceSafeList (model rest) b (widthOriginal5 rows).surfaceBody s := by
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vsoftmax") (rows ≤ i)) :
    (runOriginal5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal5]
  exact DenseRoundtrip.dense_frame rows "vsoftmax" _ _ r i outside

#axiomsClean widthOriginal5_exact
#axiomsClean safeOriginal5
#axiomsClean frameOriginal5
end
end VeriTile.Triton.FP.FA4MLA.Decode
