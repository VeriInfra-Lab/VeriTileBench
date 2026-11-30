import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.FusedRouteBiasAuxMapSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected numberEq numberLt canonicalNaN)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = (tl.load($(vsum_1_ptr) + r3_z, dtype=tl.float32) + 0.00000000000000000001)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vadd_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 256=original3 := rfl

def runOriginal3 (rest : Algebra Value32) (rows : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal3 (rest : Algebra Value32) (rows : Nat) (s : State Value32) (b : RegionName→Nat)
    (read0 : 256 ≤ b "vsum_1") (fit : rows≤256) (out : rows≤b "vadd") :
    Safety.traceSafeList (selected rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 256 by omega).trans_le read0

theorem frameOriginal3 (rest : Algebra Value32) (rows : Nat) (s : State Value32)
    (r : RegionName) (i : Nat) (outside : r≠"vadd" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vadd" _ _ r i outside

#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
