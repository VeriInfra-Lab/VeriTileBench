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

def widthCandidate3 (n : Nat) : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where(tl.load($(candidate_vscatter_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 32768=stageCandidate3 := rfl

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
    (src0 : 32768≤b "candidate_vscatter") (out : n≤b "candidate_vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthCandidate3 n).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] runCandidate3 in
theorem traceCandidate3At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vscatter") (out : n≤b "candidate_vto_copy_1") :
    ∃ t, Trace (model rest) b (widthCandidate3 n).surfaceBody s t := by
  let t := runCandidate3 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate3 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate3At

def widthCandidate4 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(candidate_vto_copy_1_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vto_copy_2_ptr) + r4_z, r4_value)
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
    (src0 : 32768≤b "candidate_vto_copy_1") (out : n≤b "candidate_vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthCandidate4 n).surfaceBody s := by
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_1"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate4 in
theorem traceCandidate4At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_1") (out : n≤b "candidate_vto_copy_2") :
    ∃ t, Trace (model rest) b (widthCandidate4 n).surfaceBody s t := by
  let t := runCandidate4 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate4 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate4At

def widthCandidate5 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r5_z / $(128)) % $(256)) * $(128)) + (r5_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r5_z, r5_value)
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
    (src0 : 32768≤b "candidate_vto_copy_2") (out : n≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate5 n).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_2"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate5 in
theorem traceCandidate5At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_2") (out : n≤b "candidate_vto_copy_3") :
    ∃ t, Trace (model rest) b (widthCandidate5 n).surfaceBody s t := by
  let t := runCandidate5 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate5 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate5At

def widthCandidate8 (n : Nat) : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r8_z = tl.arange($(n))
    r8_value = (tl.load($(candidate_vcumsum_ptr) + r8_z, dtype=tl.int64) - tl.load($(candidate_vsum_2_ptr) + r8_z, dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(candidate_vsub_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 128=stageCandidate8 := rfl

def runCandidate8 (rest : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate8 n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem safeCandidate8 (rest : Algebra Word) (n : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vsum_2") (fit : n≤128) (out : n≤b "candidate_vsub") :
    Safety.traceSafeList (model rest) b (widthCandidate8 n).surfaceBody s := by
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] runCandidate8 in
theorem traceCandidate8At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 128≤b "candidate_vcumsum") (src1 : 128≤b "candidate_vsum_2") (fit : n≤128) (out : n≤b "candidate_vsub") :
    ∃ t, Trace (model rest) b (widthCandidate8 n).surfaceBody s t := by
  let t := runCandidate8 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate8 rest n s b src0 src1 fit out⟩⟩

#axiomsClean traceCandidate8At

end
end VeriTile.Triton.FP.FusedDMergingPair
