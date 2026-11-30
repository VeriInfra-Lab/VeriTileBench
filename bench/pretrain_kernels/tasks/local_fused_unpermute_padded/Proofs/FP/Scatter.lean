import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedUnpermutePair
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
    r24_z = tl.arange($(count))
    r24_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(count)])
    for r24_lane in range($(32768)) {
      r24_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r24_lane / $(128)) % $(256)) * $(128)) + (r24_lane % $(128))), dtype=tl.int64) == tl.cast(((r24_z / $(2048)) % $(2177)), tl.int64), (r24_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r24_lane * $(2048)) + (r24_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r24_lane % $(128)) * $(2048)) + (r24_z % $(2048))), dtype=tl.bfloat16)), r24_value)
    }
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r24_z, r24_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r24_lane" (.constNat 0) (.constNat 32768)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter24Ready (count : Nat) (s : State Word) (v : Values Word .bf16 [count]) : Prop where
  line : s.regs .nat [count] "r24_z"=some (fun i=>i.1.val)
  value : s.regs .bf16 [count] "r24_value"=some v
  source : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)

def scatter24Invariant (count : Nat) (s : State Word) : Prop :=
  Scatter24Ready count s (fun _=>store16 plus16)

def scatter24Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter24StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter24StartReady (count : Nat) (rest : Algebra Word) (s : State Word)
    (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) :
    scatter24Invariant count (scatter24Start count rest s).val := by
  refine ⟨?_,?_,read⟩
  all_goals simp [scatter24Start, State.setReg, castZero, store32, store16, plus16,
    show (0.0 : ℝ) = 0 by norm_num, ofFloat, toFloat, minus64,
    show FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32) = FP.Value.zero .bf16 by decide +kernel]

def scatter24Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter24Ready count s v) :
    {t : State Word // run (model rest) (scatterStepBlock count)
      (s.setReg "r24_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter24StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter24Ready count s v) (b : RegionName→Nat)
    (lane : cursor<32768) (iCap : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") :
    Safety.traceSafeList (model rest) b (scatterStepBlock count) (s.setReg "r24_lane" .nat [] (fun _=>cursor)) := by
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

theorem scatter24StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (ready : Scatter24Ready count s (fun _=>store16 plus16)) :
    scatter24Invariant count (scatter24Step count rest s cursor (fun _=>store16 plus16) ready).val := by
  have words (j : Fin count) :
      let a := (cursor*2048+j.val%2048)/262144%256*262144+cursor%128*2048+j.val%2048
      (s.mem "candidate_vwhere_2" a).read .bf16=store16 minus16 ∨
        (s.mem "candidate_vwhere_2" a).read .bf16=store16 plus16 :=
    ready.source ⟨_,by omega⟩
  refine ⟨?_,?_,ready.source⟩
  · simp [scatter24Step,State.setReg,ready.line]
  · simp only [scatter24Step,State.setReg]
    simp
    funext i
    rcases words i.1 with neg|pos
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,neg,store16,zeroWords.2.1]
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,pos,store16,zeroWords.1]

def scatter24Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter24Ready count s v) :
    {t : State Word // run (model rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter24FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter24Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (model rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter24Frame (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter24Ready count s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter_add" ∨ count ≤ i) :
    (scatter24Finish count rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter24Finish]
  exact DenseRoundtrip.dense_frame count "candidate_vscatter_add" _ _ q i outside

theorem scatter24Observed (count : Nat) (rest : Algebra Word) (s : State Word)
    (ready : Scatter24Ready count s (fun _=>store16 plus16)) (i : Fin count) :
    (scatter24Finish count rest s (fun _=>store16 plus16) ready).val.mem "candidate_vscatter_add" i.val =
      Cell.mk .bf16 (store16 plus16) := by
  simp only [scatter24Finish]
  rw [PointwiseScratch.dense_at count "candidate_vscatter_add" _ _ _ i.isLt]
  rfl

attribute [local irreducible] scatter24Start scatter24Step scatter24Finish in
theorem scatter24ExecutionAt (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) (output : count≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b ((scatterWidth count).surfaceBody) s out ∧
      (∀ i : Fin count, out.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16)) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vscatter_add" → out.mem r j=s.mem r j := by
  let start := scatter24Start count rest s
  have first : Trace (model rest) b (scatterStartBlock count) s start.val :=
    ⟨start.property,scatter24StartSafe count rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<32768) (ok : scatter24Invariant count t) :
      ∃ u, Trace (model rest) b (scatterStepBlock count) (t.setReg "r24_lane" .nat [] (fun _=>i)) u ∧
        scatter24Invariant count u ∧ u.mem=t.mem := by
    have ready := ok
    let u := scatter24Step count rest t i (fun _=>store16 plus16) ready
    exact ⟨u.val,⟨u.property,scatter24StepSafe count rest t i (fun _=>store16 plus16) ready b bounded input data⟩,
      scatter24StepReady count rest t i ready,by unfold u scatter24Step; rfl⟩
  obtain ⟨middle,arches,proof,memory⟩ := verifiedLoopStmt
    (model rest) b "r24_lane" 32768 (scatterStepBlock count) (scatter24Invariant count) step start.val
    (scatter24StartReady count rest s read)
  let last := scatter24Finish count rest middle (fun _=>store16 plus16) proof
  have finish : Trace (model rest) b (scatterFinishBlock count) middle last.val :=
    ⟨last.property,scatter24FinishSafe count rest middle (fun _=>store16 plus16) proof b output⟩
  refine ⟨last.val,?_,?_,?_⟩
  · rw [scatterPieces count]
    exact (first.concat arches).concat finish
  · exact scatter24Observed count rest middle proof
  · intro r j keep
    have firstState : start.val.mem=s.mem := by unfold start scatter24Start; rfl
    exact (scatter24Frame count rest middle _ proof r j (Or.inl keep)).trans
      (congrArg (fun mem=>mem r j) (memory.trans firstState))

#axiomsClean scatter24StartReady
#axiomsClean scatter24StepSafe
#axiomsClean scatter24StepReady
#axiomsClean scatter24ExecutionAt
theorem scatter24Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2")
    (gathered : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16))
    (out : 4458496≤b "candidate_vscatter_add") :
    ∃ t, Trace (model rest) b stageCandidate24.surfaceBody s t ∧
      (∀ i : Fin 4458496, t.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16)) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vscatter_add" → t.mem r j=s.mem r j :=
  scatter24ExecutionAt 4458496 rest s b input data gathered out

#axiomsClean scatter24Execution
end
end VeriTile.Triton.FP.FusedUnpermutePair
