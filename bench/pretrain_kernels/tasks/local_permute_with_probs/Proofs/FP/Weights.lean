import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

def weightAddress (i slot : Nat) : Nat := (i/128)%256*6+slot%6

theorem weightAddress_bound (i slot : Nat) : weightAddress i slot<1536 := by
  unfold weightAddress
  omega

def ProbabilityWord (w : Word) : Prop := w=store32 zero32 ∨ w=store32 uniform32

structure WeightRegs (s : State Word) (v : Values Word .real [32768]) : Prop where
  offsets : s.regs .nat [32768] "r4_z"=some (fun i=>i.1.val)
  values : s.regs .real [32768] "r4_value"=some v
  uniform : ∀ i : Fin 1536, (s.mem "candidate_vsoftmax" i.val).read .real=store32 uniform32
  witness : ∀ i, ProbabilityWord (v i)

def WeightReady (s : State Word) : Prop := ∃ v, WeightRegs s v

def weightStart (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate40 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem weight_start_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate40 s := by
  simp [blockCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

theorem weight_initial (rest : Algebra Word) (s : State Word)
    (word : ∀ i : Fin 1536, (s.mem "candidate_vsoftmax" i.val).read .real=store32 uniform32) :
    WeightReady (weightStart rest s).val := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  refine ⟨fun _=>store32 zero32, ⟨?_,?_,word,fun _=>Or.inl rfl⟩⟩
  · simp [weightStart,State.setReg]
  · simp [weightStart,State.setReg,ofFloat,decimal,zero32]

def weightStep (rest : Algebra Word) (s : State Word) (lane : Nat)
    (v : Values Word .real [32768]) (ready : WeightRegs s v) :
    {t : State Word // run (model rest) loopCandidate40 (s.setReg "r4_lane" .nat [] (fun _=>lane))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.offsets]
  rfl

theorem weight_step_safe (rest : Algebra Word) (s : State Word) (lane : Nat)
    (v : Values Word .real [32768]) (ready : WeightRegs s v) (b : RegionName→Nat)
    (indices : 1536≤b "candidate_vtopk_index") (words : 1536≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b loopCandidate40 (s.setReg "r4_lane" .nat [] (fun _=>lane)) := by
  simp [loopCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.offsets,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  constructor
  · intro i
    change weightAddress i.val lane < b "candidate_vtopk_index"
    exact (weightAddress_bound i.val lane).trans_le indices
  · intro i
    change weightAddress i.val lane < b "candidate_vsoftmax"
    exact (weightAddress_bound i.val lane).trans_le words

theorem weight_step_ready (rest : Algebra Word) (s : State Word) (lane : Nat)
    (v : Values Word .real [32768]) (ready : WeightRegs s v) :
    WeightReady (weightStep rest s lane v ready).val := by
  let out := (weightStep rest s lane v ready).val
  have uniform (i : Nat) : (s.mem "candidate_vsoftmax" (weightAddress i lane)).read .real=store32 uniform32 :=
    ready.uniform ⟨_,weightAddress_bound i lane⟩
  have next : ∃ w : Values Word .real [32768],
      out.regs .real [32768] "r4_value"=some w ∧ ∀ i, ProbabilityWord (w i) := by
    simp only [out,weightStep,State.setReg]
    simp
    intro i
    try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,id_eq,
      integralMod,integralFloorDiv]
    simp only [weightAddress] at uniform
    simp only [uniform]
    split
    · intro _
      exact Or.inr rfl
    · intro unit
      exact ready.witness (i, unit)
  obtain ⟨value,available,shape⟩ := next
  refine ⟨value,⟨?_,available,ready.uniform,shape⟩⟩
  simp [out,weightStep,State.setReg,ready.offsets]

def storeWeights (rest : Algebra Word) (s : State Word) (v : Values Word .real [32768])
    (ready : WeightRegs s v) :
    {t : State Word // run (model rest) blockCandidate41 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate41,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.offsets]
  rfl

theorem store_weights_safe (rest : Algebra Word) (s : State Word) (v : Values Word .real [32768])
    (ready : WeightRegs s v) (b : RegionName→Nat) (out : 32768≤b "candidate_vscatter_1") :
    Safety.traceSafeList (model rest) b blockCandidate41 s := by
  simp [blockCandidate41,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.offsets,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  intro i
  exact i.isLt.trans_le out

theorem stored_weight (rest : Algebra Word) (s : State Word) (v : Values Word .real [32768])
    (ready : WeightRegs s v) (i : Fin 32768) :
    ProbabilityWord ((storeWeights rest s v ready).val.mem "candidate_vscatter_1" i.val |>.read .real) := by
  simp only [storeWeights]
  rw [PointwiseScratch.dense_at 32768 "candidate_vscatter_1" _ _ _ i.isLt]
  simpa [ofFloat,toFloat,Cell.read,VeriTile.Triton.FP.PermutePair.castZero] using ready.witness (i,PUnit.unit)

theorem weight_frame (rest : Algebra Word) (s : State Word) (v : Values Word .real [32768])
    (ready : WeightRegs s v) (r : RegionName) (j : Nat) (other : r≠"candidate_vscatter_1") :
    (storeWeights rest s v ready).val.mem r j=s.mem r j := by
  simp only [storeWeights]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vscatter_1" _ _ r j (Or.inl other)

attribute [local irreducible] weightStart weightStep storeWeights in
theorem execute_weights (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (indices : 1536≤b "candidate_vtopk_index") (words : 1536≤b "candidate_vsoftmax") (out : 32768≤b "candidate_vscatter_1")
    (uniform : ∀ i : Fin 1536, (s.mem "candidate_vsoftmax" i.val).read .real=store32 uniform32) :
    ∃ t, Trace (model rest) b stageCandidate4.surfaceBody s t ∧
      (∀ i : Fin 32768, ProbabilityWord ((t.mem "candidate_vscatter_1" i.val).read .real)) ∧
      ∀ r j, r≠("candidate_vscatter_1" : RegionName) → t.mem r j=s.mem r j := by
  let pre := weightStart rest s
  have first : Trace (model rest) b blockCandidate40 s pre.val := ⟨pre.property,weight_start_safe rest s b⟩
  have step (i : Nat) (mid : State Word) (_ : i<6) (inv : WeightReady mid) :
      ∃ t, Trace (model rest) b loopCandidate40 (mid.setReg "r4_lane" .nat [] (fun _=>i)) t ∧ WeightReady t ∧ t.mem=mid.mem := by
    rcases inv with ⟨v,h⟩
    let next := weightStep rest mid i v h
    exact ⟨next.val,⟨next.property,weight_step_safe rest mid i v h b indices words⟩,
      weight_step_ready rest mid i v h,by unfold next weightStep; rfl⟩
  obtain ⟨mid,counted,⟨v,h⟩,frame⟩ := verifiedLoopStmt (model rest) b "r4_lane" 6 loopCandidate40
    WeightReady step pre.val (weight_initial rest s uniform)
  let result := storeWeights rest mid v h
  have finish : Trace (model rest) b blockCandidate41 mid result.val := ⟨result.property,store_weights_safe rest mid v h b out⟩
  have preFrame : pre.val.mem=s.mem := by unfold pre weightStart; rfl
  refine ⟨result.val,?_,stored_weight rest mid v h,?_⟩
  · rw [piecesCandidate4]
    exact (first.concat counted).concat finish
  · intro r j other
    exact (weight_frame rest mid v h r j other).trans (congrArg (fun mem=>mem r j) (frame.trans preFrame))

#axiomsClean weight_initial
#axiomsClean weight_step_safe
#axiomsClean weight_step_ready
#axiomsClean execute_weights
end
end VeriTile.Triton.FP.PermuteProbabilityPair
