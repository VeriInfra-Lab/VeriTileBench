import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OneIteration
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM.WGrad (range_single signed_range_single range_single_safe signed_range_single_safe)
open VeriTile.Triton.FP.ChunkedLM (model sum_fp32 sum_real max_fp32 max_real indexed_max argmax compare_lt)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal30 (rows : Nat) : ComputeKernel :=
  let vmax_1_index_ptr : RegionName := "vmax_1_index"
  let vadd_3_ptr : RegionName := "vadd_3"
  let vadd_4_ptr : RegionName := "vadd_4"
  let vscatter_1_ptr : RegionName := "vscatter_1"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.broadcast_to(tl.load($(vadd_4_ptr) + ((((r30_z / $(1024)) % $(320)) * $(1024)) + (r30_z % $(1024))), dtype=tl.float32), [$(rows)])
    for r30_lane in range($(1)) {
      r30_value = tl.where(tl.load($(vmax_1_index_ptr) + ((r30_z / $(1024)) % $(320)), dtype=tl.int64) == tl.cast((r30_z % $(1024)), tl.int64), tl.load($(vadd_3_ptr) + ((r30_z / $(1024)) % $(320)), dtype=tl.float32), r30_value)
    }
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vscatter_1_ptr) + r30_z, r30_value)
  }

theorem widthOriginal30_exact : widthOriginal30 327680=original30 := rfl

def runOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 327680≤b "vadd_4") (read1 : 320≤b "vmax_1_index") (read2 : 320≤b "vadd_3") (fit : rows≤327680) (out : rows≤b "vscatter_1") :
    Safety.traceSafeList (model rest) b (widthOriginal30 rows).surfaceBody s := by
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,range_single_safe,signed_range_single_safe]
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
    (r : RegionName) (i : Nat) (outside : r≠"vscatter_1" ∨ rows ≤ i) :
    (runOriginal30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal30]
  exact DenseRoundtrip.dense_frame rows "vscatter_1" _ _ r i outside

#axiomsClean widthOriginal30_exact
#axiomsClean safeOriginal30
#axiomsClean frameOriginal30
end
end VeriTile.Triton.FP.ChunkedLM.DX
