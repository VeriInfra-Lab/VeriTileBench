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

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.full([], $(0), dtype=tl.int64)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 32768=original9 := rfl

def runOriginal9 (rest : Algebra Value32) (rows : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (widthOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal9 (rest : Algebra Value32) (rows : Nat) (s : State Value32) (b : RegionName→Nat)
    (fit : rows≤32768) (out : rows≤b "vto_copy") :
    Safety.traceSafeList (selected rest) b (widthOriginal9 rows).surfaceBody s := by
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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


theorem frameOriginal9 (rest : Algebra Value32) (rows : Nat) (s : State Value32)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
