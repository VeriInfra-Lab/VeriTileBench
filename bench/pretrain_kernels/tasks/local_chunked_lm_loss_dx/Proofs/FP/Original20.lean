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

def widthOriginal20 (rows : Nat) : ComputeKernel :=
  let vneg_2_ptr : RegionName := "vneg_2"
  let vsum_4_ptr : RegionName := "vsum_4"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(vneg_2_ptr) + r20_z, dtype=tl.float32) + tl.load($(vsum_4_ptr) + r20_z, dtype=tl.float32))
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vadd_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 320=original20 := rfl

def runOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,range_single,signed_range_single,evalOp_unfold,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,indexed_max,argmax,TileShape.axisDim,compare_lt]
  try rfl

theorem safeOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 320≤b "vneg_2") (read1 : 320≤b "vsum_4") (fit : rows≤320) (out : rows≤b "vadd") :
    Safety.traceSafeList (model rest) b (widthOriginal20 rows).surfaceBody s := by
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd" ∨ rows ≤ i) :
    (runOriginal20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal20]
  exact DenseRoundtrip.dense_frame rows "vadd" _ _ r i outside

#axiomsClean widthOriginal20_exact
#axiomsClean safeOriginal20
#axiomsClean frameOriginal20
end
end VeriTile.Triton.FP.ChunkedLM.DX
