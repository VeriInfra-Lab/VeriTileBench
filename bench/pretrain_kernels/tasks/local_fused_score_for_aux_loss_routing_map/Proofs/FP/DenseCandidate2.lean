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

def widthCandidate2 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = (tl.load($(candidate_vsum_1_ptr) + r2_z, dtype=tl.float32) + 0.00000000000000000001)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vadd_ptr) + r2_z, r2_value)
  }

theorem widthCandidate2_exact : widthCandidate2 256=candidate2 := rfl

def runCandidate2 (rest : Algebra Value32) (rows : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (widthCandidate2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate2 (rest : Algebra Value32) (rows : Nat) (s : State Value32) (b : RegionName→Nat)
    (read0 : 256 ≤ b "candidate_vsum_1") (fit : rows≤256) (out : rows≤b "candidate_vadd") :
    Safety.traceSafeList (selected rest) b (widthCandidate2 rows).surfaceBody s := by
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate2 (rest : Algebra Value32) (rows : Nat) (s : State Value32)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd" ∨ rows ≤ i) :
    (runCandidate2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate2]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd" _ _ r i outside

#axiomsClean safeCandidate2
#axiomsClean frameCandidate2

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
