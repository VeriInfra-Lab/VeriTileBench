import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Dense4

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.FusedPermutePair (clampIndex clampIndex_bound)
theorem safeCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vclamp_min") (cap1 : 4458496≤b "candidate_vscatter_add")
    (output : rows≤b "candidate_vindex") :
    Safety.traceSafeList (model rest) b (widthCandidate27 rows).surfaceBody s := by
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change clampIndex i.val < b "candidate_vclamp_min"
    exact (clampIndex_bound _).trans_le cap0
  · intro i
    change scatterIndex s i.val < b "candidate_vscatter_add"
    exact (scatterIndex_bound _ _).trans_le cap1
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate27

theorem safeCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 67108864≤b "candidate_vindex")
    (output : rows≤b "candidate_vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthCandidate28 rows).surfaceBody s := by
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeCandidate28

theorem safeCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vge") (cap1 : 67108864≤b "candidate_vto_copy_6")
    (output : rows≤b "candidate_vwhere_4") :
    Safety.traceSafeList (model rest) b (widthCandidate29 rows).surfaceBody s := by
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeCandidate29

theorem safeCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 32768≤b "candidate_vto_copy")
    (output : rows≤b "candidate_vto_copy_7") :
    Safety.traceSafeList (model rest) b (widthCandidate30 rows).surfaceBody s := by
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128 < b "candidate_vto_copy"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate30

end
end VeriTile.Triton.FP.FusedUnpermutePair
