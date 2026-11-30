import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense0

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "input0")
    (output : rows≤b "vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 2048 i.val<b "input0"
    exact (address_bound 256 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeOriginal0

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "vto_copy_1")
    (output : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 2048 i.val<b "vto_copy_1"
    exact (address_bound 256 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeOriginal1

theorem safeCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vscatter_1")
    (output : rows≤b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (widthCandidate5 rows).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 128 i.val<b "candidate_vscatter_1"
    exact (address_bound 256 128 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate5

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "input0")
    (output : rows≤b "candidate_vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals intro i
  · change address 256 2048 i.val<b "input0"
    exact (address_bound 256 2048 i.val (by decide) (by decide)).trans_le cap0
  · exact i.isLt.trans_le output

#axiomsClean safeCandidate6

end
end VeriTile.Triton.FP.PermuteProbabilityPair
