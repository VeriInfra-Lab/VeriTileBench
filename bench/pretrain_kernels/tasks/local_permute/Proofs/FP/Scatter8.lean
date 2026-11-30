import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def scatterWidth (count : Nat) : ComputeKernel :=
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_select_ptr : RegionName := "candidate_vindex_select"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r8_z = tl.arange($(count))
    r8_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(count)])
    for r8_lane in range($(256)) {
      r8_value = tl.where(tl.load($(candidate_vremainder_ptr) + r8_lane, dtype=tl.int64) == tl.cast(((r8_z / $(2048)) % $(256)), tl.int64), (r8_value + tl.load($(candidate_vindex_select_ptr) + (((r8_lane % $(256)) * $(2048)) + (r8_z % $(2048))), dtype=tl.bfloat16)), r8_value)
    }
    r8_value = r8_value.to(tl.bfloat16)
    r8_value = tl.broadcast_to(r8_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r8_z, r8_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r8_lane" (.constNat 0) (.constNat 256)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter8Ready (count : Nat) (s : State Word) (v : Values Word .bf16 [count]) : Prop where
  line : s.regs .nat [count] "r8_z"=some (fun i=>i.1.val)
  value : s.regs .bf16 [count] "r8_value"=some v
  source : ∀ i : Fin 524288, (s.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16

def scatter8Invariant (count : Nat) (s : State Word) : Prop :=
  Scatter8Ready count s (fun _=>store16 plus16)

def scatter8Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (profile rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem scatter8StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (profile rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]

theorem scatter8StartReady (count : Nat) (rest : Algebra Word) (s : State Word)
    (read : ∀ i : Fin 524288, (s.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16) :
    scatter8Invariant count (scatter8Start count rest s).val := by
  have decimal : (0.0 : ℝ) = 0 := by norm_num
  refine ⟨?_,?_,read⟩
  all_goals simp [scatter8Start, State.setReg, castZero, store32, store16, plus16, decimal, ofFloat, toFloat, minus64]

def scatter8Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter8Ready count s v) :
    {t : State Word // run (profile rest) (scatterStepBlock count)
      (s.setReg "r8_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,ready.line,ready.value]
  rfl

theorem scatter8StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter8Ready count s v) (b : RegionName→Nat)
    (lane : cursor<256) (iCap : 256≤b "candidate_vremainder") (data : 524288≤b "candidate_vindex_select") :
    Safety.traceSafeList (profile rest) b (scatterStepBlock count) (s.setReg "r8_lane" .nat [] (fun _=>cursor)) := by
  simp [scatterStepBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,ready.line,ready.value]
  constructor
  · exact lane.trans_le iCap
  · intro i
    change cursor%256*2048+i.val%2048<b "candidate_vindex_select"
    omega

theorem scatter8StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (ready : Scatter8Ready count s (fun _=>store16 plus16)) :
    scatter8Invariant count (scatter8Step count rest s cursor (fun _=>store16 plus16) ready).val := by
  have words (j : Fin count) :
      (s.mem "candidate_vindex_select" (cursor%256*2048+j.val%2048)).read .bf16=store16 minus16 :=
    ready.source ⟨_,by omega⟩
  refine ⟨?_,?_,ready.source⟩
  · simp [scatter8Step,State.setReg,ready.line]
  · simp only [scatter8Step,State.setReg]
    simp
    funext i
    have sample := words i.1
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
      ofFloat,toFloat,sample,store16,signedZeroAddition]

def scatter8Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter8Ready count s v) :
    {t : State Word // run (profile rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,ready.line,ready.value]
  rfl

theorem scatter8FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter8Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (profile rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter8Frame (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter8Ready count s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter_add" ∨ count ≤ i) :
    (scatter8Finish count rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter8Finish]
  exact DenseRoundtrip.dense_frame count "candidate_vscatter_add" _ _ q i outside

theorem scatter8Observed (count : Nat) (rest : Algebra Word) (s : State Word)
    (ready : Scatter8Ready count s (fun _=>store16 plus16)) (i : Fin count) :
    (scatter8Finish count rest s (fun _=>store16 plus16) ready).val.mem "candidate_vscatter_add" i.val =
      Cell.mk .bf16 (store16 plus16) := by
  simp only [scatter8Finish]
  rw [PointwiseScratch.dense_at count "candidate_vscatter_add" _ _ _ i.isLt]
  rfl

attribute [local irreducible] scatter8Start scatter8Step scatter8Finish in
theorem scatter8ExecutionAt (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 256≤b "candidate_vremainder") (data : 524288≤b "candidate_vindex_select") (read : ∀ i : Fin 524288, (s.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16) (output : count≤b "candidate_vscatter_add") :
    ∃ out, Trace (profile rest) b ((scatterWidth count).surfaceBody) s out ∧
      ∀ i : Fin count, out.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16) := by
  let start := scatter8Start count rest s
  have first : Trace (profile rest) b (scatterStartBlock count) s start.val :=
    ⟨start.property,scatter8StartSafe count rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<256) (ok : scatter8Invariant count t) :
      ∃ u, Trace (profile rest) b (scatterStepBlock count) (t.setReg "r8_lane" .nat [] (fun _=>i)) u ∧
        scatter8Invariant count u ∧ u.mem=t.mem := by
    have ready := ok
    let u := scatter8Step count rest t i (fun _=>store16 plus16) ready
    exact ⟨u.val,⟨u.property,scatter8StepSafe count rest t i (fun _=>store16 plus16) ready b bounded input data⟩,
      scatter8StepReady count rest t i ready,by unfold u scatter8Step; rfl⟩
  obtain ⟨middle,arches,proof,memory⟩ := verifiedLoopStmt
    (profile rest) b "r8_lane" 256 (scatterStepBlock count) (scatter8Invariant count) step start.val
    (scatter8StartReady count rest s read)
  let last := scatter8Finish count rest middle (fun _=>store16 plus16) proof
  have finish : Trace (profile rest) b (scatterFinishBlock count) middle last.val :=
    ⟨last.property,scatter8FinishSafe count rest middle (fun _=>store16 plus16) proof b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [scatterPieces count]
    exact (first.concat arches).concat finish
  · exact scatter8Observed count rest middle proof

#axiomsClean scatter8StartReady
#axiomsClean scatter8StepSafe
#axiomsClean scatter8StepReady
#axiomsClean scatter8ExecutionAt
theorem scatter8Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 256≤b "candidate_vremainder") (data : 524288≤b "candidate_vindex_select")
    (gathered : ∀ i : Fin 524288, (s.mem "candidate_vindex_select" i.val).read .bf16=store16 minus16)
    (out : 524288≤b "candidate_vscatter_add") :
    ∃ t, Trace (profile rest) b stageCandidate8.surfaceBody s t ∧
      ∀ i : Fin 524288, t.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16) :=
  scatter8ExecutionAt 524288 rest s b input data gathered out

#axiomsClean scatter8Execution
end
end VeriTile.Triton.FP.PermutePair
