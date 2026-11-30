import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedDProbsPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.PermuteProbabilityPair (model signedRemainder)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def gatherAddress (s : State Word) (i : Nat) : Nat :=
  (signedRemainder ((s.mem "candidate_vwhere_1" (i/128%256*128+i%128)).read .int) 1537).toNat

theorem gatherAddress_bound (s : State Word) (i : Nat) : gatherAddress s i<1537 := by
  have upper (x : Int) : signedRemainder x 1537<1537 := by
    unfold signedRemainder
    split <;> omega
  unfold gatherAddress
  have h := upper ((s.mem "candidate_vwhere_1" (i/128%256*128+i%128)).read .int)
  omega

def widthCandidate14 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r14_z = tl.arange($(n))
    r14_value = tl.where(tl.load($(candidate_vto_copy_5_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int1), tl.load($(candidate_vadd_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r14_value = tl.broadcast_to(r14_value, [$(n)])
    tl.store($(candidate_vwhere_ptr) + r14_z, r14_value)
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
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vadd") (out : n≤b "candidate_vwhere") :
    Safety.traceSafeList (model rest) b (widthCandidate14 n).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_5"
    omega
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vadd"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate14 in
theorem traceCandidate14At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vadd") (out : n≤b "candidate_vwhere") :
    ∃ t, Trace (model rest) b (widthCandidate14 n).surfaceBody s t := by
  let t := runCandidate14 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate14 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate14At

def widthCandidate15 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r15_z = tl.arange($(n))
    r15_value = tl.where(tl.load($(candidate_vto_copy_5_ptr) + ((((r15_z / $(128)) % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_ptr) + ((((r15_z / $(128)) % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int64), tl.full([], $(1536), dtype=tl.int64))
    r15_value = tl.broadcast_to(r15_value, [$(n)])
    tl.store($(candidate_vwhere_1_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 32768=stageCandidate15 := rfl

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
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vwhere_1") :
    Safety.traceSafeList (model rest) b (widthCandidate15 n).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_5"
    omega
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate15 in
theorem traceCandidate15At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vwhere") (out : n≤b "candidate_vwhere_1") :
    ∃ t, Trace (model rest) b (widthCandidate15 n).surfaceBody s t := by
  let t := runCandidate15 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate15 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate15At

def widthCandidate16 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r16_z = tl.arange($(n))
    r16_value = tl.where(((r16_z >= $(0)) & (r16_z < $(1536)) & ((r16_z - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_3_ptr) + ((r16_z - $(0)) % $(1536)), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(n)])
    tl.store($(candidate_vslice_backward_ptr) + r16_z, r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 1537=stageCandidate16 := rfl

def runCandidate16 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate16 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 1536≤b "candidate_vto_copy_3") (out : n≤b "candidate_vslice_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate16 n).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val%1536<b "candidate_vto_copy_3"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate16 in
theorem traceCandidate16At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 1536≤b "candidate_vto_copy_3") (out : n≤b "candidate_vslice_backward") :
    ∃ t, Trace (model rest) b (widthCandidate16 n).surfaceBody s t := by
  let t := runCandidate16 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate16 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate16At

def widthCandidate17 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  triton {
    r17_z = tl.arange($(n))
    r17_value = tl.load($(candidate_vslice_backward_ptr) + (tl.load($(candidate_vwhere_1_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int64) % $(1537)), dtype=tl.bfloat16)
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(n)])
    tl.store($(candidate_vgather_ptr) + r17_z, r17_value)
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
    (src0 : 32768≤b "candidate_vwhere_1") (src1 : 1537≤b "candidate_vslice_backward") (out : n≤b "candidate_vgather") :
    Safety.traceSafeList (model rest) b (widthCandidate17 n).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere_1"
    omega
  · intro i
    change gatherAddress s i.val<b "candidate_vslice_backward"
    exact (gatherAddress_bound _ _).trans_le src1
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate17 in
theorem traceCandidate17At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vwhere_1") (src1 : 1537≤b "candidate_vslice_backward") (out : n≤b "candidate_vgather") :
    ∃ t, Trace (model rest) b (widthCandidate17 n).surfaceBody s t := by
  let t := runCandidate17 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate17 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate17At

end
end VeriTile.Triton.FP.FusedDProbsPair
