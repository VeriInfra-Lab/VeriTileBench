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

def widthCandidate3 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(input0_ptr) + r3_z, dtype=tl.float64)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 1536=stageCandidate3 := rfl

def runCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate3 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 1536≤b "input0") (fit : n≤1536) (out : n≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate3 n).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val<b "input0"
    exact i.isLt.trans_le (fit.trans src0)
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate3 in
theorem traceCandidate3At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 1536≤b "input0") (fit : n≤1536) (out : n≤b "candidate_vto_copy_3") :
    ∃ t, Trace (model rest) b (widthCandidate3 n).surfaceBody s t := by
  let t := runCandidate3 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate3 rest n s b src0 fit out⟩⟩

#axiomsClean traceCandidate3At

def widthCandidate4 (n : Nat) : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.where(tl.load($(candidate_vscatter_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vto_copy_4_ptr) + r4_z, r4_value)
  }

theorem widthCandidate4_exact : widthCandidate4 32768=stageCandidate4 := rfl

def runCandidate4 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate4 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate4 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vscatter") (out : n≤b "candidate_vto_copy_4") :
    Safety.traceSafeList (model rest) b (widthCandidate4 n).surfaceBody s := by
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vscatter"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate4 in
theorem traceCandidate4At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vscatter") (out : n≤b "candidate_vto_copy_4") :
    ∃ t, Trace (model rest) b (widthCandidate4 n).surfaceBody s t := by
  let t := runCandidate4 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate4 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate4At

def widthCandidate5 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(candidate_vto_copy_4_ptr) + ((((r5_z / $(128)) % $(256)) * $(128)) + (r5_z % $(128))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vto_copy_5_ptr) + r5_z, r5_value)
  }

theorem widthCandidate5_exact : widthCandidate5 32768=stageCandidate5 := rfl

def runCandidate5 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate5 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate5 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vto_copy_4") (out : n≤b "candidate_vto_copy_5") :
    Safety.traceSafeList (model rest) b (widthCandidate5 n).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_4"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate5 in
theorem traceCandidate5At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_4") (out : n≤b "candidate_vto_copy_5") :
    ∃ t, Trace (model rest) b (widthCandidate5 n).surfaceBody s t := by
  let t := runCandidate5 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate5 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate5At

def widthCandidate6 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.where(tl.load($(candidate_vto_copy_5_ptr) + ((((r6_z / $(128)) % $(256)) * $(128)) + (r6_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vto_copy_6_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 32768=stageCandidate6 := rfl

def runCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 32768≤b "candidate_vto_copy_5") (out : n≤b "candidate_vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthCandidate6 n).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] runCandidate6 in
theorem traceCandidate6At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_5") (out : n≤b "candidate_vto_copy_6") :
    ∃ t, Trace (model rest) b (widthCandidate6 n).surfaceBody s t := by
  let t := runCandidate6 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate6 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate6At

end
end VeriTile.Triton.FP.FusedDProbsPair
