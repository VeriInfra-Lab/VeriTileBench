import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Dense5

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

theorem safeCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vto_copy_7")
    (output : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate25 rows).surfaceBody s := by
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048 < b "candidate_vto_copy_7"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate25

end
end VeriTile.Triton.FP.FusedPermutePair
