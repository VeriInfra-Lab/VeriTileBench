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

def widthCandidate14 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r14_z = tl.arange($(n))
    r14_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64), tl.full([], $(1536), dtype=tl.int64))
    r14_value = tl.broadcast_to(r14_value, [$(n)])
    tl.store($(candidate_vwhere_1_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 32768=stageCandidate14 := rfl

def runCandidate14 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate14 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vto_copy_2") (src1 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vwhere_1") :
    Safety.traceSafeList (model rest) b (widthCandidate14 n).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_2"
    omega
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate14 in
theorem traceCandidate14At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_2") (src1 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vwhere_1") :
    ∃ t, Trace (model rest) b (widthCandidate14 n).surfaceBody s t := by
  let t := runCandidate14 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate14 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate14At

def widthCandidate15 (n : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  triton {
    r15_z = tl.arange($(n))
    r15_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r15_z / $(262144)) % $(256)) * $(128)) + ((r15_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(parameter1_ptr) + ((((r15_z / $(262144)) % $(256)) * $(2048)) + (r15_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(n)])
    tl.store($(candidate_vwhere_2_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 67108864=stageCandidate15 := rfl

def runCandidate15 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate15 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate15 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vto_copy_2") (src1 : 524288≤b "parameter1") (out : n≤b "candidate_vwhere_2") :
    Safety.traceSafeList (model rest) b (widthCandidate15 n).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*128+i.val/2048%128<b "candidate_vto_copy_2"
    omega
  · intro i
    change i.val/262144%256*2048+i.val%2048<b "parameter1"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate15 in
theorem traceCandidate15At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_2") (src1 : 524288≤b "parameter1") (out : n≤b "candidate_vwhere_2") :
    ∃ t, Trace (model rest) b (widthCandidate15 n).surfaceBody s t := by
  let t := runCandidate15 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate15 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate15At

def widthCandidate17 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r17_z = tl.arange($(n))
    r17_value = (tl.load($(candidate_vwhere_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int64) >= tl.full([], $(0), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(n)])
    tl.store($(candidate_vge_ptr) + r17_z, r17_value)
  }

theorem widthCandidate17_exact : widthCandidate17 32768=stageCandidate17 := rfl

def runCandidate17 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate17 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vge") :
    Safety.traceSafeList (model rest) b (widthCandidate17 n).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate17 in
theorem traceCandidate17At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vge") :
    ∃ t, Trace (model rest) b (widthCandidate17 n).surfaceBody s t := by
  let t := runCandidate17 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate17 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate17At

def widthCandidate18 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r18_z = tl.arange($(n))
    r18_value = tl.maximum(tl.load($(candidate_vwhere_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r18_value = tl.broadcast_to(r18_value, [$(n)])
    tl.store($(candidate_vclamp_min_ptr) + r18_z, r18_value)
  }

theorem widthCandidate18_exact : widthCandidate18 32768=stageCandidate18 := rfl

def runCandidate18 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate18 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate18 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vclamp_min") :
    Safety.traceSafeList (model rest) b (widthCandidate18 n).surfaceBody s := by
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate18 in
theorem traceCandidate18At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vclamp_min") :
    ∃ t, Trace (model rest) b (widthCandidate18 n).surfaceBody s t := by
  let t := runCandidate18 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate18 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate18At

end
end VeriTile.Triton.FP.FusedDMergingPair
