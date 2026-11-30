import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense2

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 1536≤b "candidate_vindex") (inputRows : rows≤1536)
    (output : rows≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · exact i.isLt.trans_le (inputRows.trans cap0)
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate13

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 3145728≤b "candidate_vto_copy_2") (cap1 : 1536≤b "candidate_vto_copy_3")
    (output : rows≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 1536 2048 i.val<b "candidate_vto_copy_2"
    exact (address_bound 1536 2048 i.val (by decide) (by decide)).trans_le cap0
  · change (i.val/2048)%1536<b "candidate_vto_copy_3"
    omega
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate14

theorem safeCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vscatter_add")
    (output : rows≤b "candidate_vto_copy_4") :
    Safety.traceSafeList (model rest) b (widthCandidate16 rows).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 2048 i.val<b "candidate_vscatter_add"
    exact (address_bound 256 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate16

theorem safeCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vto_copy_4")
    (output : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate17 rows).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 2048 i.val<b "candidate_vto_copy_4"
    exact (address_bound 256 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate17

end
end VeriTile.Triton.FP.PermuteProbabilityPair
