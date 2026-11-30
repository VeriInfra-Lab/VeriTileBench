import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16 castZero plus16 verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def scatterWidth (count : Nat) : ComputeKernel :=
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r15_z = tl.arange($(count))
    r15_value = tl.broadcast_to(0.0, [$(count)])
    for r15_lane in range($(1536)) {
      r15_value = tl.where(tl.load($(candidate_vremainder_ptr) + r15_lane, dtype=tl.int64) == tl.cast(((r15_z / $(2048)) % $(256)), tl.int64), (r15_value + tl.load($(candidate_vmul_ptr) + (((r15_lane % $(1536)) * $(2048)) + (r15_z % $(2048))), dtype=tl.float32)), r15_value)
    }
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r15_z, r15_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r15_lane" (.constNat 0) (.constNat 1536)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter15Ready (count : Nat) (s : State Word) (v : Values Word .real [count]) : Prop where
  line : s.regs .nat [count] "r15_z"=some (fun i=>i.1.val)
  value : s.regs .real [count] "r15_value"=some v
  source : ∀ i : Fin 3145728, (s.mem "candidate_vmul" i.val).read .real=store32 negative32

def scatter15Invariant (count : Nat) (s : State Word) : Prop :=
  Scatter15Ready count s (fun _=>store32 zero32)

def scatter15Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter15StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter15StartReady (count : Nat) (rest : Algebra Word) (s : State Word)
    (read : ∀ i : Fin 3145728, (s.mem "candidate_vmul" i.val).read .real=store32 negative32) :
    scatter15Invariant count (scatter15Start count rest s).val := by
  refine ⟨?_,?_,read⟩
  all_goals simp [scatter15Start, State.setReg, castZero, store32, store16, plus16, zero32,
    show (0.0 : ℝ) = 0 by norm_num]

def scatter15Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .real [count]) (ready : Scatter15Ready count s v) :
    {t : State Word // run (model rest) (scatterStepBlock count)
      (s.setReg "r15_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter15StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .real [count]) (ready : Scatter15Ready count s v) (b : RegionName→Nat)
    (lane : cursor<1536) (iCap : 1536≤b "candidate_vremainder") (data : 3145728≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (scatterStepBlock count) (s.setReg "r15_lane" .nat [] (fun _=>cursor)) := by
  simp [scatterStepBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  constructor
  · exact lane.trans_le iCap
  · intro i
    change cursor%1536*2048+i.val%2048<b "candidate_vmul"
    omega

theorem scatter15StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (ready : Scatter15Ready count s (fun _=>store32 zero32)) :
    scatter15Invariant count (scatter15Step count rest s cursor (fun _=>store32 zero32) ready).val := by
  have words (j : Fin count) :
      (s.mem "candidate_vmul" (cursor%1536*2048+j.val%2048)).read .real=store32 negative32 :=
    ready.source ⟨_,by omega⟩
  refine ⟨?_,?_,ready.source⟩
  · simp [scatter15Step,State.setReg,ready.line]
  · simp only [scatter15Step,State.setReg]
    simp
    funext i
    have sample := words i.1
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
      ofFloat,toFloat,sample,store32,signedProducts.2.2.2]

def scatter15Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .real [count])
    (ready : Scatter15Ready count s v) :
    {t : State Word // run (model rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter15FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .real [count])
    (ready : Scatter15Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (model rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter15Frame (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .real [count])
    (ready : Scatter15Ready count s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter_add" ∨ count ≤ i) :
    (scatter15Finish count rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter15Finish]
  exact DenseRoundtrip.dense_frame count "candidate_vscatter_add" _ _ q i outside

theorem scatter15Observed (count : Nat) (rest : Algebra Word) (s : State Word)
    (ready : Scatter15Ready count s (fun _=>store32 zero32)) (i : Fin count) :
    (scatter15Finish count rest s (fun _=>store32 zero32) ready).val.mem "candidate_vscatter_add" i.val =
      Cell.mk .real (store32 zero32) := by
  simp only [scatter15Finish]
  rw [PointwiseScratch.dense_at count "candidate_vscatter_add" _ _ _ i.isLt]
  rfl

attribute [local irreducible] scatter15Start scatter15Step scatter15Finish in
theorem scatter15ExecutionAt (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 1536≤b "candidate_vremainder") (data : 3145728≤b "candidate_vmul") (read : ∀ i : Fin 3145728, (s.mem "candidate_vmul" i.val).read .real=store32 negative32) (output : count≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b ((scatterWidth count).surfaceBody) s out ∧
      ∀ i : Fin count, out.mem "candidate_vscatter_add" i.val=Cell.mk .real (store32 zero32) := by
  let start := scatter15Start count rest s
  have first : Trace (model rest) b (scatterStartBlock count) s start.val :=
    ⟨start.property,scatter15StartSafe count rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<1536) (ok : scatter15Invariant count t) :
      ∃ u, Trace (model rest) b (scatterStepBlock count) (t.setReg "r15_lane" .nat [] (fun _=>i)) u ∧
        scatter15Invariant count u ∧ u.mem=t.mem := by
    have ready := ok
    let u := scatter15Step count rest t i (fun _=>store32 zero32) ready
    exact ⟨u.val,⟨u.property,scatter15StepSafe count rest t i (fun _=>store32 zero32) ready b bounded input data⟩,
      scatter15StepReady count rest t i ready,by unfold u scatter15Step; rfl⟩
  obtain ⟨middle,arches,proof,memory⟩ := verifiedLoopStmt
    (model rest) b "r15_lane" 1536 (scatterStepBlock count) (scatter15Invariant count) step start.val
    (scatter15StartReady count rest s read)
  let last := scatter15Finish count rest middle (fun _=>store32 zero32) proof
  have finish : Trace (model rest) b (scatterFinishBlock count) middle last.val :=
    ⟨last.property,scatter15FinishSafe count rest middle (fun _=>store32 zero32) proof b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [scatterPieces count]
    exact (first.concat arches).concat finish
  · exact scatter15Observed count rest middle proof

#axiomsClean scatter15StartReady
#axiomsClean scatter15StepSafe
#axiomsClean scatter15StepReady
#axiomsClean scatter15ExecutionAt
theorem scatter15Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 1536≤b "candidate_vremainder") (data : 3145728≤b "candidate_vmul")
    (gathered : ∀ i : Fin 3145728, (s.mem "candidate_vmul" i.val).read .real=store32 negative32)
    (out : 524288≤b "candidate_vscatter_add") :
    ∃ t, Trace (model rest) b stageCandidate15.surfaceBody s t ∧
      ∀ i : Fin 524288, t.mem "candidate_vscatter_add" i.val=Cell.mk .real (store32 zero32) :=
  scatter15ExecutionAt 524288 rest s b input data gathered out

#axiomsClean scatter15Execution
end
end VeriTile.Triton.FP.PermuteProbabilityPair
