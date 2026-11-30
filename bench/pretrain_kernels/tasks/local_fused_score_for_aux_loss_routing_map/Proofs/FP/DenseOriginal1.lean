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

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vsigmoid_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 32768=original1 := rfl

def runOriginal1 (rest : Algebra Value32) (rows : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal1 (rest : Algebra Value32) (rows : Nat) (s : State Value32) (b : RegionName→Nat)
    (read0 : 32768 ≤ b "input0") (fit : rows≤32768) (out : rows≤b "vsigmoid") :
    Safety.traceSafeList (selected rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 32768 by omega).trans_le read0

theorem frameOriginal1 (rest : Algebra Value32) (rows : Nat) (s : State Value32)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid" ∨ rows ≤ i) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame rows "vsigmoid" _ _ r i outside

#axiomsClean safeOriginal1
#axiomsClean frameOriginal1

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
