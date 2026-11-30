import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedWeightedPair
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
    r20_z = tl.arange($(count))
    r20_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(count)])
    for r20_lane in range($(32768)) {
      r20_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r20_lane / $(128)) % $(256)) * $(128)) + (r20_lane % $(128))), dtype=tl.int64) == tl.cast(((r20_z / $(2048)) % $(1537)), tl.int64), (r20_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r20_lane * $(2048)) + (r20_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r20_lane % $(128)) * $(2048)) + (r20_z % $(2048))), dtype=tl.bfloat16)), r20_value)
    }
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r20_z, r20_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r20_lane" (.constNat 0) (.constNat 32768)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter20Ready (count : Nat) (s : State Word) (v : Values Word .bf16 [count]) : Prop where
  line : s.regs .nat [count] "r20_z"=some (fun i=>i.1.val)
  value : s.regs .bf16 [count] "r20_value"=some v
  source : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)

def scatter20Invariant (count : Nat) (s : State Word) : Prop :=
  Scatter20Ready count s (fun _=>store16 plus16)

def scatter20Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter20StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter20StartReady (count : Nat) (rest : Algebra Word) (s : State Word)
    (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) :
    scatter20Invariant count (scatter20Start count rest s).val := by
  refine ⟨?_,?_,read⟩
  all_goals simp [scatter20Start, State.setReg, castZero, store32, store16, plus16,
    show (0.0 : ℝ) = 0 by norm_num, ofFloat, toFloat, minus64,
    show FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32) = FP.Value.zero .bf16 by decide +kernel]

def scatter20Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter20Ready count s v) :
    {t : State Word // run (model rest) (scatterStepBlock count)
      (s.setReg "r20_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter20StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter20Ready count s v) (b : RegionName→Nat)
    (lane : cursor<32768) (iCap : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") :
    Safety.traceSafeList (model rest) b (scatterStepBlock count) (s.setReg "r20_lane" .nat [] (fun _=>cursor)) := by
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

theorem scatter20StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (ready : Scatter20Ready count s (fun _=>store16 plus16)) :
    scatter20Invariant count (scatter20Step count rest s cursor (fun _=>store16 plus16) ready).val := by
  have words (j : Fin count) :
      let a := (cursor*2048+j.val%2048)/262144%256*262144+cursor%128*2048+j.val%2048
      (s.mem "candidate_vwhere_2" a).read .bf16=store16 minus16 ∨
        (s.mem "candidate_vwhere_2" a).read .bf16=store16 plus16 :=
    ready.source ⟨_,by omega⟩
  refine ⟨?_,?_,ready.source⟩
  · simp [scatter20Step,State.setReg,ready.line]
  · simp only [scatter20Step,State.setReg]
    simp
    funext i
    rcases words i.1 with neg|pos
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,neg,store16,zeroWords.2.1]
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,pos,store16,zeroWords.1]

def scatter20Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter20Ready count s v) :
    {t : State Word // run (model rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter20FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter20Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (model rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter20Frame (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter20Ready count s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter_add" ∨ count ≤ i) :
    (scatter20Finish count rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter20Finish]
  exact DenseRoundtrip.dense_frame count "candidate_vscatter_add" _ _ q i outside

theorem scatter20Observed (count : Nat) (rest : Algebra Word) (s : State Word)
    (ready : Scatter20Ready count s (fun _=>store16 plus16)) (i : Fin count) :
    (scatter20Finish count rest s (fun _=>store16 plus16) ready).val.mem "candidate_vscatter_add" i.val =
      Cell.mk .bf16 (store16 plus16) := by
  simp only [scatter20Finish]
  rw [PointwiseScratch.dense_at count "candidate_vscatter_add" _ _ _ i.isLt]
  rfl

attribute [local irreducible] scatter20Start scatter20Step scatter20Finish in
theorem scatter20ExecutionAt (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) (output : count≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b ((scatterWidth count).surfaceBody) s out ∧
      (∀ i : Fin count, out.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16)) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vscatter_add" → out.mem r j=s.mem r j := by
  let start := scatter20Start count rest s
  have first : Trace (model rest) b (scatterStartBlock count) s start.val :=
    ⟨start.property,scatter20StartSafe count rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<32768) (ok : scatter20Invariant count t) :
      ∃ u, Trace (model rest) b (scatterStepBlock count) (t.setReg "r20_lane" .nat [] (fun _=>i)) u ∧
        scatter20Invariant count u ∧ u.mem=t.mem := by
    have ready := ok
    let u := scatter20Step count rest t i (fun _=>store16 plus16) ready
    exact ⟨u.val,⟨u.property,scatter20StepSafe count rest t i (fun _=>store16 plus16) ready b bounded input data⟩,
      scatter20StepReady count rest t i ready,by unfold u scatter20Step; rfl⟩
  obtain ⟨middle,arches,proof,memory⟩ := verifiedLoopStmt
    (model rest) b "r20_lane" 32768 (scatterStepBlock count) (scatter20Invariant count) step start.val
    (scatter20StartReady count rest s read)
  let last := scatter20Finish count rest middle (fun _=>store16 plus16) proof
  have finish : Trace (model rest) b (scatterFinishBlock count) middle last.val :=
    ⟨last.property,scatter20FinishSafe count rest middle (fun _=>store16 plus16) proof b output⟩
  refine ⟨last.val,?_,?_,?_⟩
  · rw [scatterPieces count]
    exact (first.concat arches).concat finish
  · exact scatter20Observed count rest middle proof
  · intro r j keep
    have firstState : start.val.mem=s.mem := by unfold start scatter20Start; rfl
    exact (scatter20Frame count rest middle _ proof r j (Or.inl keep)).trans
      (congrArg (fun mem=>mem r j) (memory.trans firstState))

#axiomsClean scatter20StartReady
#axiomsClean scatter20StepSafe
#axiomsClean scatter20StepReady
#axiomsClean scatter20ExecutionAt
theorem scatter20Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2")
    (gathered : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16))
    (out : 3147776≤b "candidate_vscatter_add") :
    ∃ t, Trace (model rest) b stageCandidate20.surfaceBody s t ∧
      (∀ i : Fin 3147776, t.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16)) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vscatter_add" → t.mem r j=s.mem r j :=
  scatter20ExecutionAt 3147776 rest s b input data gathered out

#axiomsClean scatter20Execution
end
end VeriTile.Triton.FP.FusedWeightedPair
