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

def widthCandidate23 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  triton {
    r23_z = tl.arange($(n))
    r23_value = tl.load($(candidate_vto_copy_8_ptr) + ((((r23_z / $(2048)) % $(256)) * $(2048)) + (r23_z % $(2048))), dtype=tl.bfloat16)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(n)])
    tl.store($(candidate_vto_copy_9_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 524288=stageCandidate23 := rfl

def runCandidate23 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate23 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "candidate_vto_copy_8") (out : n≤b "candidate_vto_copy_9") :
    Safety.traceSafeList (model rest) b (widthCandidate23 n).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/2048%256*2048+i.val%2048<b "candidate_vto_copy_8"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate23 in
theorem traceCandidate23At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 524288≤b "candidate_vto_copy_8") (out : n≤b "candidate_vto_copy_9") :
    ∃ t, Trace (model rest) b (widthCandidate23 n).surfaceBody s t := by
  let t := runCandidate23 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate23 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate23At

def widthCandidate24 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r24_z = tl.arange($(n))
    r24_value = (tl.load($(candidate_vto_copy_9_ptr) + ((((r24_z / $(262144)) % $(256)) * $(2048)) + (r24_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vwhere_3_ptr) + ((((r24_z / $(262144)) % $(256)) * $(262144)) + (((r24_z / $(2048)) % $(128)) * $(2048)) + (r24_z % $(2048))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(n)])
    tl.store($(candidate_vmul_1_ptr) + r24_z, r24_value)
  }

theorem widthCandidate24_exact : widthCandidate24 67108864=stageCandidate24 := rfl

def runCandidate24 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate24 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate24 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 524288≤b "candidate_vto_copy_9") (src1 : 67108864≤b "candidate_vwhere_3") (out : n≤b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b (widthCandidate24 n).surfaceBody s := by
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/262144%256*2048+i.val%2048<b "candidate_vto_copy_9"
    omega
  · intro i
    change i.val/262144%256*262144+i.val/2048%128*2048+i.val%2048<b "candidate_vwhere_3"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate24 in
theorem traceCandidate24At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 524288≤b "candidate_vto_copy_9") (src1 : 67108864≤b "candidate_vwhere_3") (out : n≤b "candidate_vmul_1") :
    ∃ t, Trace (model rest) b (widthCandidate24 n).surfaceBody s t := by
  let t := runCandidate24 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate24 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate24At

def widthCandidate25 (n : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  triton {
    r25_z = tl.arange($(n))
    r25_lane = tl.arange($(2048))
    r25_value = tl.sum(tl.load($(candidate_vmul_1_ptr) + ((((r25_z[:, None] / $(128)) % $(256)) * $(262144)) + ((r25_z[:, None] % $(128)) * $(2048)) + r25_lane[None, :]), dtype=tl.float32), axis=1)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(n)])
    tl.store($(candidate_vsum_4_ptr) + r25_z, r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 32768=stageCandidate25 := rfl

def runCandidate25 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate25 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate25 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 67108864≤b "candidate_vmul_1") (out : n≤b "candidate_vsum_4") :
    Safety.traceSafeList (model rest) b (widthCandidate25 n).surfaceBody s := by
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i j
    change i.val/128%256*262144+i.val%128*2048+j.val<b "candidate_vmul_1"
    have lane := j.isLt
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate25 in
theorem traceCandidate25At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 67108864≤b "candidate_vmul_1") (out : n≤b "candidate_vsum_4") :
    ∃ t, Trace (model rest) b (widthCandidate25 n).surfaceBody s t := by
  let t := runCandidate25 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate25 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate25At

def widthCandidate26 (n : Nat) : ComputeKernel :=
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  triton {
    r26_z = tl.arange($(n))
    r26_value = tl.load($(candidate_vsum_4_ptr) + ((((r26_z / $(128)) % $(256)) * $(128)) + (r26_z % $(128))), dtype=tl.float32)
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(n)])
    tl.store($(candidate_vto_copy_10_ptr) + r26_z, r26_value)
  }

theorem widthCandidate26_exact : widthCandidate26 32768=stageCandidate26 := rfl

def runCandidate26 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate26 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate26 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vsum_4") (out : n≤b "candidate_vto_copy_10") :
    Safety.traceSafeList (model rest) b (widthCandidate26 n).surfaceBody s := by
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vsum_4"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate26 in
theorem traceCandidate26At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vsum_4") (out : n≤b "candidate_vto_copy_10") :
    ∃ t, Trace (model rest) b (widthCandidate26 n).surfaceBody s t := by
  let t := runCandidate26 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate26 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate26At

end
end VeriTile.Triton.FP.FusedDMergingPair
