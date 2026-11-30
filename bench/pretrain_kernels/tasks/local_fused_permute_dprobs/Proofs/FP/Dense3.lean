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

def widthCandidate18 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    r18_z = tl.arange($(n))
    r18_value = tl.where(tl.load($(candidate_vto_copy_5_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int1), tl.load($(candidate_vgather_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(n)])
    tl.store($(candidate_vwhere_4_ptr) + r18_z, r18_value)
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
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vgather") (out : n≤b "candidate_vwhere_4") :
    Safety.traceSafeList (model rest) b (widthCandidate18 n).surfaceBody s := by
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vto_copy_5"
    omega
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vgather"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate18 in
theorem traceCandidate18At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vto_copy_5") (src1 : 32768≤b "candidate_vgather") (out : n≤b "candidate_vwhere_4") :
    ∃ t, Trace (model rest) b (widthCandidate18 n).surfaceBody s t := by
  let t := runCandidate18 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate18 rest n s b src0 src1 out⟩⟩

#axiomsClean traceCandidate18At

def widthCandidate19 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vwhere_4_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate19_exact : widthCandidate19 32768=stageCandidate19 := rfl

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
    (src0 : 32768≤b "candidate_vwhere_4") (out : n≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate19 n).surfaceBody s := by
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  · intro i
    change i.val/128%256*128+i.val%128<b "candidate_vwhere_4"
    omega
  · intro i
    exact i.isLt.trans_le out

attribute [local irreducible] runCandidate19 in
theorem traceCandidate19At (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (s : State Word)
    (src0 : 32768≤b "candidate_vwhere_4") (out : n≤b "out") :
    ∃ t, Trace (model rest) b (widthCandidate19 n).surfaceBody s t := by
  let t := runCandidate19 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate19 rest n s b src0 out⟩⟩

#axiomsClean traceCandidate19At

end
end VeriTile.Triton.FP.FusedDProbsPair
