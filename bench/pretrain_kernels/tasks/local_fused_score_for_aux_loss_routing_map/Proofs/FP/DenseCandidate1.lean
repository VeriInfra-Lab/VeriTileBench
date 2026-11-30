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

def widthCandidate1 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_lane = tl.arange($(128))
    r1_value = tl.sum(tl.load($(candidate_vsigmoid_ptr) + ((r1_z[:, None] * $(128)) + r1_lane[None, :]), dtype=tl.float32), axis=1)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vsum_1_ptr) + r1_z, r1_value)
  }

theorem widthCandidate1_exact : widthCandidate1 256=candidate1 := rfl

def runCandidate1 (rest : Algebra Value32) (rows : Nat) (s : State Value32) :
    {t : State Value32 // run (selected rest) (widthCandidate1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate1 (rest : Algebra Value32) (rows : Nat) (s : State Value32) (b : RegionName→Nat)
    (read0 : 32768 ≤ b "candidate_vsigmoid") (fit : rows≤256) (out : rows≤b "candidate_vsum_1") :
    Safety.traceSafeList (selected rest) b (widthCandidate1 rows).surfaceBody s := by
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate1 (rest : Algebra Value32) (rows : Nat) (s : State Value32)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_1" ∨ rows ≤ i) :
    (runCandidate1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate1]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_1" _ _ r i outside

#axiomsClean safeCandidate1
#axiomsClean frameCandidate1

end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
