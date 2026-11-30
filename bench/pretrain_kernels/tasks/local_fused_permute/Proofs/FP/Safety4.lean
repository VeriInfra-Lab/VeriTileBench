import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Dense4

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

theorem safeCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 67108864≤b "candidate_vindex")
    (output : rows≤b "candidate_vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthCandidate21 rows).surfaceBody s := by
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048 < b "candidate_vindex"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate21

theorem safeCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vge") (cap1 : 67108864≤b "candidate_vto_copy_6")
    (output : rows≤b "candidate_vwhere_3") :
    Safety.traceSafeList (model rest) b (widthCandidate22 rows).surfaceBody s := by
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*128+i.val/2048%128 < b "candidate_vge"
    omega
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048 < b "candidate_vto_copy_6"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate22

theorem safeCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 67108864≤b "candidate_vwhere_3")
    (output : rows≤b "candidate_vsum_3") :
    Safety.traceSafeList (model rest) b (widthCandidate23 rows).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i j
    change i.val/2048%256*262144+j.val*2048+i.val%2048 < b "candidate_vwhere_3"
    have lane := j.isLt
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate23

theorem safeCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vsum_3")
    (output : rows≤b "candidate_vto_copy_7") :
    Safety.traceSafeList (model rest) b (widthCandidate24 rows).surfaceBody s := by
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048 < b "candidate_vsum_3"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate24

end
end VeriTile.Triton.FP.FusedPermutePair
