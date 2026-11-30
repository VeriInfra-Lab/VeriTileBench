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

def widthCandidate9 (n : Nat) : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r9_z = tl.arange($(n))
    r9_value = (tl.load($(candidate_vcumsum_ptr) + r9_z, dtype=tl.int64) - tl.load($(candidate_vsum_2_ptr) + r9_z, dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(candidate_vsub_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 128=stageCandidate9 := rfl

def runCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate9 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vsum_2") (fit : n≤128) (out : n≤b "candidate_vsub") :
    Safety.traceSafeList (model rest) b (widthCandidate9 n).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val<b "candidate_vcumsum"
    exact i.isLt.trans_le (fit.trans src0)
  · intro i
    change i.val<b "candidate_vsum_2"
    exact i.isLt.trans_le (fit.trans src1)
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate9 in
theorem traceCandidate9At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vsum_2") (fit : n≤128) (out : n≤b "candidate_vsub") :
    ∃ t, Trace (model rest) b (widthCandidate9 n).surfaceBody s t := by
  let t := runCandidate9 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate9 rest n s b src0 src1 fit out⟩⟩

#axiomsClean traceCandidate9At

def widthCandidate10 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.where(tl.load($(candidate_vto_copy_5_ptr) + ((((r10_z / $(128)) % $(256)) * $(128)) + (r10_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(candidate_vto_copy_7_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 32768=stageCandidate10 := rfl

def runCandidate10 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate10 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vto_copy_5") (out : n≤b "candidate_vto_copy_7") :
    Safety.traceSafeList (model rest) b (widthCandidate10 n).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_5"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate10 in
theorem traceCandidate10At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_5") (out : n≤b "candidate_vto_copy_7") :
    ∃ t, Trace (model rest) b (widthCandidate10 n).surfaceBody s t := by
  let t := runCandidate10 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate10 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate10At

def widthCandidate12 (n : Nat) : ComputeKernel :=
  let candidate_vcumsum_1_ptr : RegionName := "candidate_vcumsum_1"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r12_z = tl.arange($(n))
    r12_value = (tl.load($(candidate_vcumsum_1_ptr) + ((((r12_z / $(128)) % $(256)) * $(128)) + (r12_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r12_value = tl.broadcast_to(r12_value, [$(n)])
    tl.store($(candidate_vsub_1_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 32768=stageCandidate12 := rfl

def runCandidate12 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate12 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vcumsum_1") (out : n≤b "candidate_vsub_1") :
    Safety.traceSafeList (model rest) b (widthCandidate12 n).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vcumsum_1"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate12 in
theorem traceCandidate12At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vcumsum_1") (out : n≤b "candidate_vsub_1") :
    ∃ t, Trace (model rest) b (widthCandidate12 n).surfaceBody s t := by
  let t := runCandidate12 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate12 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate12At

def widthCandidate13 (n : Nat) : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r13_z = tl.arange($(n))
    r13_value = (tl.load($(candidate_vsub_1_ptr) + ((((r13_z / $(128)) % $(256)) * $(128)) + (r13_z % $(128))), dtype=tl.int64) + tl.load($(candidate_vsub_ptr) + (r13_z % $(128)), dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(n)])
    tl.store($(candidate_vadd_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 32768=stageCandidate13 := rfl

def runCandidate13 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate13 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vsub_1") (src1 : 128≤b "candidate_vsub") (out : n≤b "candidate_vadd") :
    Safety.traceSafeList (model rest) b (widthCandidate13 n).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vsub_1"
    omega
  · intro i
    change i.val%128<b "candidate_vsub"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate13 in
theorem traceCandidate13At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vsub_1") (src1 : 128≤b "candidate_vsub") (out : n≤b "candidate_vadd") :
    ∃ t, Trace (model rest) b (widthCandidate13 n).surfaceBody s t := by
  let t := runCandidate13 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate13 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate13At

end
end VeriTile.Triton.FP.FusedDProbsPair
