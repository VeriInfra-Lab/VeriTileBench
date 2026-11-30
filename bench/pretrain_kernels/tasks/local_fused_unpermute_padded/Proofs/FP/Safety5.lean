import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Dense5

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
theorem safeCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 67108864≤b "candidate_vwhere_4")
    (cap1 : 32768≤b "candidate_vto_copy_7")
    (output : rows≤b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b (widthCandidate31 rows).surfaceBody s := by
  simp [widthCandidate31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048 < b "candidate_vwhere_4"
    omega
  · intro i
    change i.val/262144%256*128+i.val/2048%128 < b "candidate_vto_copy_7"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate31

theorem safeCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 67108864≤b "candidate_vmul_1")
    (output : rows≤b "candidate_vsum_3") :
    Safety.traceSafeList (model rest) b (widthCandidate32 rows).surfaceBody s := by
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i j
    change i.val/2048%256*262144+j.val*2048+i.val%2048 < b "candidate_vmul_1"
    have lane := j.isLt
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate32

theorem safeCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vsum_3")
    (output : rows≤b "candidate_vto_copy_8") :
    Safety.traceSafeList (model rest) b (widthCandidate33 rows).surfaceBody s := by
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

#axiomsClean safeCandidate33

theorem safeCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName→Nat) (cap0 : 524288≤b "candidate_vto_copy_8")
    (output : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate34 rows).surfaceBody s := by
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048 < b "candidate_vto_copy_8"
    omega
  · intro i
    exact i.isLt.trans_le output

#axiomsClean safeCandidate34

end
end VeriTile.Triton.FP.FusedUnpermutePair
