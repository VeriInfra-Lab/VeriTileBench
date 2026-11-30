import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Data
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedDMergingPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.FusedPermutePair (zeroWords)
attribute [local irreducible] TileShape.allIndices List.finRange

def scatterWidth (count : Nat) : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r16_z = tl.arange($(count))
    r16_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(count)])
    for r16_lane in range($(32768)) {
      r16_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r16_lane / $(128)) % $(256)) * $(128)) + (r16_lane % $(128))), dtype=tl.int64) == tl.cast(((r16_z / $(2048)) % $(1537)), tl.int64), (r16_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r16_lane * $(2048)) + (r16_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r16_lane % $(128)) * $(2048)) + (r16_z % $(2048))), dtype=tl.bfloat16)), r16_value)
    }
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r16_z, r16_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r16_lane" (.constNat 0) (.constNat 32768)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter16Ready (count : Nat) (s : State Word) (v : Values Word .bf16 [count]) : Prop where
  line : s.regs .nat [count] "r16_z"=some (fun i=>i.1.val)
  value : s.regs .bf16 [count] "r16_value"=some v
def scatter16Invariant (count : Nat) (s : State Word) : Prop :=
  ∃ v, Scatter16Ready count s v

def scatter16Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter16StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter16StartReady (count : Nat) (rest : Algebra Word) (s : State Word) :
    scatter16Invariant count (scatter16Start count rest s).val := by
  have line : (scatter16Start count rest s).val.regs .nat [count] "r16_z"=some (fun i=>i.1.val) := by
    simp [scatter16Start,State.setReg]
  have value : ∃ v : Values Word .bf16 [count],
      (scatter16Start count rest s).val.regs .bf16 [count] "r16_value"=some v := by
    simp [scatter16Start,State.setReg]
  obtain ⟨values,ok⟩ := value
  exact ⟨values,⟨line,ok⟩⟩

def scatter16Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter16Ready count s v) :
    {t : State Word // run (model rest) (scatterStepBlock count)
      (s.setReg "r16_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter16StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter16Ready count s v) (b : RegionName→Nat)
    (lane : cursor<32768) (iCap : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") :
    Safety.traceSafeList (model rest) b (scatterStepBlock count) (s.setReg "r16_lane" .nat [] (fun _=>cursor)) := by
  simp [scatterStepBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  constructor
  · change cursor/128%256*128+cursor%128 < b "candidate_vwhere_1"
    omega
  · intro i
    change (cursor*2048+i.val%2048)/262144%256*262144+cursor%128*2048+i.val%2048 < b "candidate_vwhere_2"
    omega

theorem scatter16StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter16Ready count s v) :
    scatter16Invariant count (scatter16Step count rest s cursor v ready).val := by
  let t := (scatter16Step count rest s cursor v ready).val
  have value : ∃ v : Values Word .bf16 [count], t.regs .bf16 [count] "r16_value"=some v := by
    simp [t,scatter16Step,State.setReg]
  obtain ⟨new,closed⟩ := value
  refine ⟨new,⟨?_,closed⟩⟩
  simp [t,scatter16Step,State.setReg,ready.line]

def scatter16Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter16Ready count s v) :
    {t : State Word // run (model rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter16FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter16Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (model rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

attribute [local irreducible] scatter16Start scatter16Step scatter16Finish in
theorem executeScatterAt (n : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2")
    (output : n≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b (scatterWidth n).surfaceBody s out := by
  let start := scatter16Start n rest s
  have first : Trace (model rest) b (scatterStartBlock n) s start.val :=
    ⟨start.property,scatter16StartSafe n rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<32768) (ok : scatter16Invariant n t) :
      ∃ u, Trace (model rest) b (scatterStepBlock n) (t.setReg "r16_lane" .nat [] (fun _=>i)) u ∧
        scatter16Invariant n u ∧ u.mem=t.mem := by
    obtain ⟨v,ready⟩ := ok
    let u := scatter16Step n rest t i v ready
    exact ⟨u.val,⟨u.property,scatter16StepSafe n rest t i v ready b bounded input data⟩,
      scatter16StepReady n rest t i v ready,by unfold u scatter16Step; rfl⟩
  obtain ⟨middle,loop,⟨v,ready⟩,_⟩ := verifiedLoopStmt
    (model rest) b "r16_lane" 32768 (scatterStepBlock n) (scatter16Invariant n) step start.val
    (scatter16StartReady n rest s)
  let last := scatter16Finish n rest middle v ready
  have finish : Trace (model rest) b (scatterFinishBlock n) middle last.val :=
    ⟨last.property,scatter16FinishSafe n rest middle v ready b output⟩
  rw [scatterPieces]
  exact ⟨last.val,(first.concat loop).concat finish⟩

theorem executeScatter (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2")
    (output : 3147776≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b stageCandidate16.surfaceBody s out :=
  executeScatterAt 3147776 rest s b input data output

#axiomsClean executeScatter
end
end VeriTile.Triton.FP.FusedDMergingPair
