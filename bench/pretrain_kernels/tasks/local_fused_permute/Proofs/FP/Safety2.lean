import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Dense2

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vcumsum_1")
    (output : rows≤b "candidate_vsub_1") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vcumsum_1"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate12

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vsub_1") (cap1 : 128≤b "candidate_vsub")
    (output : rows≤b "candidate_vadd") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vsub_1"
    omega
  · intro i
    change i.val%128 < b "candidate_vsub"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate13

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vto_copy_3") (cap1 : 32768≤b "candidate_vadd")
    (output : rows≤b "candidate_vwhere") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vto_copy_3"
    omega
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vadd"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate14

theorem safeCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vto_copy_3") (cap1 : 32768≤b "candidate_vwhere")
    (output : rows≤b "candidate_vwhere_1") :
    Safety.traceSafeList (model rest) b (widthCandidate15 rows).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vto_copy_3"
    omega
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vwhere"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate15

end
end VeriTile.Triton.FP.FusedPermutePair
