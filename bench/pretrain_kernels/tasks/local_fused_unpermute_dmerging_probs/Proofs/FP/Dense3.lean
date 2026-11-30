import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Addresses
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedDMergingPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.PermuteProbabilityPair (model signedRemainder)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open VeriTile.Triton.FP.FusedWeightedPair (scatterIndex scatterIndex_bound)

def widthCandidate19 (n : Nat) : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r19_z = tl.arange($(n))
    r19_value = tl.load($(candidate_vscatter_add_ptr) + (((tl.load($(candidate_vclamp_min_ptr) + ((((((r19_z / $(2048)) % $(32768)) / $(128)) % $(256)) * $(128)) + (((r19_z / $(2048)) % $(32768)) % $(128))), dtype=tl.int64) % $(1537)) * $(2048)) + (r19_z % $(2048))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(n)])
    tl.store($(candidate_vindex_ptr) + r19_z, r19_value)
  }

theorem widthCandidate19_exact : widthCandidate19 67108864=stageCandidate19 := rfl

def runCandidate19 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate19 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate19 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vclamp_min") (src1 : 3147776≤b "candidate_vscatter_add") (out : n≤b "candidate_vindex") :
    Safety.traceSafeList (model rest) b (widthCandidate19 n).surfaceBody s := by
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%32768/128%256*128+i.val/2048%128<b "candidate_vclamp_min"
    omega
  · intro i
    change scatterIndex s i.val<b "candidate_vscatter_add"
    exact (scatterIndex_bound _ _).trans_le src1
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate19 in
theorem traceCandidate19At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vclamp_min") (src1 : 3147776≤b "candidate_vscatter_add") (out : n≤b "candidate_vindex") :
    ∃ t, Trace (model rest) b (widthCandidate19 n).surfaceBody s t := by
  let t := runCandidate19 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate19 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate19At

def widthCandidate20 (n : Nat) : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r20_z = tl.arange($(n))
    r20_value = tl.load($(candidate_vindex_ptr) + ((((r20_z / $(262144)) % $(256)) * $(262144)) + (((r20_z / $(2048)) % $(128)) * $(2048)) + (r20_z % $(2048))), dtype=tl.bfloat16)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(n)])
    tl.store($(candidate_vto_copy_5_ptr) + r20_z, r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 67108864=stageCandidate20 := rfl

def runCandidate20 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate20 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate20 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 67108864≤b "candidate_vindex") (out : n≤b "candidate_vto_copy_5") :
    Safety.traceSafeList (model rest) b (widthCandidate20 n).surfaceBody s := by
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048<b "candidate_vindex"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate20 in
theorem traceCandidate20At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 67108864≤b "candidate_vindex") (out : n≤b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate20 n).surfaceBody s t := by
  let t := runCandidate20 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate20 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate20At

def widthCandidate21 (n : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  triton {
    r21_z = tl.arange($(n))
    r21_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r21_z / $(262144)) % $(256)) * $(128)) + ((r21_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_5_ptr) + ((((r21_z / $(262144)) % $(256)) * $(262144)) + (((r21_z / $(2048)) % $(128)) * $(2048)) + (r21_z % $(2048))), dtype=tl.float32), 0.0)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(n)])
    tl.store($(candidate_vwhere_3_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 67108864=stageCandidate21 := rfl

def runCandidate21 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate21 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate21 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vge") (src1 : 67108864≤b "candidate_vto_copy_5") (out : n≤b "candidate_vwhere_3") :
    Safety.traceSafeList (model rest) b (widthCandidate21 n).surfaceBody s := by
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*128+i.val/2048%128<b "candidate_vge"
    omega
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048<b "candidate_vto_copy_5"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate21 in
theorem traceCandidate21At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vge") (src1 : 67108864≤b "candidate_vto_copy_5") (out : n≤b "candidate_vwhere_3") :
    ∃ t, Trace (model rest) b (widthCandidate21 n).surfaceBody s t := by
  let t := runCandidate21 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate21 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate21At

def widthCandidate22 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r22_z = tl.arange($(n))
    r22_value = tl.load($(input0_ptr) + ((((r22_z / $(2048)) % $(256)) * $(2048)) + (r22_z % $(2048))), dtype=tl.float64)
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(n)])
    tl.store($(candidate_vto_copy_8_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 524288=stageCandidate22 := rfl

def runCandidate22 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate22 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate22 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "input0") (out : n≤b "candidate_vto_copy_8") :
    Safety.traceSafeList (model rest) b (widthCandidate22 n).surfaceBody s := by
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048<b "input0"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate22 in
theorem traceCandidate22At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 524288≤b "input0") (out : n≤b "candidate_vto_copy_8") :
    ∃ t, Trace (model rest) b (widthCandidate22 n).surfaceBody s t := by
  let t := runCandidate22 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate22 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate22At

end
end VeriTile.Triton.FP.FusedDMergingPair
