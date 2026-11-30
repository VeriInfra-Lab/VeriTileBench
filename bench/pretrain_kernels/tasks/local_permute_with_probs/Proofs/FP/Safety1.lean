import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense1

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem safeCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vsort_index") (inputRows : rows≤32768)
    (output : rows≤b "candidate_vremainder") :
    Safety.traceSafeList (model rest) b (widthCandidate9 rows).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · exact i.isLt.trans_le (inputRows.trans cap0)
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate9

theorem safeCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vsort_index") (cap1 : 32768≤b "candidate_vto_copy") (inputRows : rows≤32768)
    (output : rows≤b "candidate_vindex") :
    Safety.traceSafeList (model rest) b (widthCandidate10 rows).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · exact i.isLt.trans_le (inputRows.trans cap0)
  · simpa [weightGatherAddress,signedRemainder] using (weightGatherAddress_bound s i.val).trans_le cap1
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate10

theorem safeCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 1536≤b "candidate_vremainder") (cap1 : 524288≤b "candidate_vto_copy_1")
    (output : rows≤b "candidate_vindex_select") :
    Safety.traceSafeList (model rest) b (widthCandidate11 rows).surfaceBody s := by
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change (i.val/2048)%1536<b "candidate_vremainder"
    omega
  · change tokenGatherAddress s i.val<b "candidate_vto_copy_1"
    exact (tokenGatherAddress_bound s i.val).trans_le cap1
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate11

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 3145728≤b "candidate_vindex_select")
    (output : rows≤b "candidate_vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 1536 2048 i.val<b "candidate_vindex_select"
    exact (address_bound 1536 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate12

end
end VeriTile.Triton.FP.PermuteProbabilityPair
