import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 castZero minus64 verifiedLoopStmt)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def scatterWidth (count : Nat) : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r17_z = tl.arange($(count))
    r17_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(count)])
    for r17_lane in range($(32768)) {
      r17_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r17_lane / $(128)) % $(256)) * $(128)) + (r17_lane % $(128))), dtype=tl.int64) == tl.cast(((r17_z / $(2048)) % $(257)), tl.int64), (r17_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r17_lane * $(2048)) + (r17_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r17_lane % $(128)) * $(2048)) + (r17_z % $(2048))), dtype=tl.bfloat16)), r17_value)
    }
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(count)])
    tl.store($(candidate_vscatter_add_ptr) + r17_z, r17_value)
  }

def scatterStartBlock (count : Nat) := (scatterWidth count).surfaceBody.take 2
def scatterTail (count : Nat) := (scatterWidth count).surfaceBody.drop 2
def scatterStepBlock (count : Nat) : List ComputeStmt :=
  match (scatterTail count).head? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []
def scatterFinishBlock (count : Nat) := (scatterTail count).drop 1
theorem scatterPieces (count : Nat) : (scatterWidth count).surfaceBody =
    scatterStartBlock count ++ [.forRangeDyn "r17_lane" (.constNat 0) (.constNat 32768)
      (.constNat 1) (scatterStepBlock count)] ++ scatterFinishBlock count := rfl

structure Scatter17Ready (count : Nat) (s : State Word) (v : Values Word .bf16 [count]) : Prop where
  line : s.regs .nat [count] "r17_z"=some (fun i=>i.1.val)
  value : s.regs .bf16 [count] "r17_value"=some v
  source : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)

def scatter17Invariant (count : Nat) (s : State Word) : Prop :=
  Scatter17Ready count s (fun _=>store16 plus16)

def scatter17Start (count : Nat) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (scatterStartBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStartBlock,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter17StartSafe (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (scatterStartBlock count) s := by
  simp [scatterStartBlock,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter17StartReady (count : Nat) (rest : Algebra Word) (s : State Word)
    (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) :
    scatter17Invariant count (scatter17Start count rest s).val := by
  refine ⟨?_,?_,read⟩
  all_goals simp [scatter17Start, State.setReg, castZero, store32, store16, plus16,
    show (0.0 : ℝ) = 0 by norm_num, ofFloat, toFloat, minus64]

def scatter17Step (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter17Ready count s v) :
    {t : State Word // run (model rest) (scatterStepBlock count)
      (s.setReg "r17_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterStepBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter17StepSafe (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bf16 [count]) (ready : Scatter17Ready count s v) (b : RegionName→Nat)
    (lane : cursor<32768) (iCap : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") :
    Safety.traceSafeList (model rest) b (scatterStepBlock count) (s.setReg "r17_lane" .nat [] (fun _=>cursor)) := by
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

theorem scatter17StepReady (count : Nat) (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (ready : Scatter17Ready count s (fun _=>store16 plus16)) :
    scatter17Invariant count (scatter17Step count rest s cursor (fun _=>store16 plus16) ready).val := by
  have words (j : Fin count) :
      let a := (cursor*2048+j.val%2048)/262144%256*262144+cursor%128*2048+j.val%2048
      (s.mem "candidate_vwhere_2" a).read .bf16=store16 minus16 ∨
        (s.mem "candidate_vwhere_2" a).read .bf16=store16 plus16 :=
    ready.source ⟨_,by omega⟩
  refine ⟨?_,?_,ready.source⟩
  · simp [scatter17Step,State.setReg,ready.line]
  · simp only [scatter17Step,State.setReg]
    simp
    funext i
    rcases words i.1 with neg|pos
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,neg,store16,zeroWords.2.1]
    · simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,integralFloorDiv,
        ofFloat,toFloat,pos,store16,zeroWords.1]

def scatter17Finish (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter17Ready count s v) :
    {t : State Word // run (model rest) (scatterFinishBlock count) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterFinishBlock,scatterTail,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter17FinishSafe (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter17Ready count s v) (b : RegionName→Nat) (out : count≤b "candidate_vscatter_add") :
    Safety.traceSafeList (model rest) b (scatterFinishBlock count) s := by
  simp [scatterFinishBlock,scatterTail,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,scatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter17Frame (count : Nat) (rest : Algebra Word) (s : State Word) (v : Values Word .bf16 [count])
    (ready : Scatter17Ready count s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter_add" ∨ count ≤ i) :
    (scatter17Finish count rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter17Finish]
  exact DenseRoundtrip.dense_frame count "candidate_vscatter_add" _ _ q i outside

theorem scatter17Observed (count : Nat) (rest : Algebra Word) (s : State Word)
    (ready : Scatter17Ready count s (fun _=>store16 plus16)) (i : Fin count) :
    (scatter17Finish count rest s (fun _=>store16 plus16) ready).val.mem "candidate_vscatter_add" i.val =
      Cell.mk .bf16 (store16 plus16) := by
  simp only [scatter17Finish]
  rw [PointwiseScratch.dense_at count "candidate_vscatter_add" _ _ _ i.isLt]
  rfl

attribute [local irreducible] scatter17Start scatter17Step scatter17Finish in
theorem scatter17ExecutionAt (count : Nat) (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2") (read : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16)) (output : count≤b "candidate_vscatter_add") :
    ∃ out, Trace (model rest) b ((scatterWidth count).surfaceBody) s out ∧
      ∀ i : Fin count, out.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16) := by
  let start := scatter17Start count rest s
  have first : Trace (model rest) b (scatterStartBlock count) s start.val :=
    ⟨start.property,scatter17StartSafe count rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<32768) (ok : scatter17Invariant count t) :
      ∃ u, Trace (model rest) b (scatterStepBlock count) (t.setReg "r17_lane" .nat [] (fun _=>i)) u ∧
        scatter17Invariant count u ∧ u.mem=t.mem := by
    have ready := ok
    let u := scatter17Step count rest t i (fun _=>store16 plus16) ready
    exact ⟨u.val,⟨u.property,scatter17StepSafe count rest t i (fun _=>store16 plus16) ready b bounded input data⟩,
      scatter17StepReady count rest t i ready,by unfold u scatter17Step; rfl⟩
  obtain ⟨middle,arches,proof,memory⟩ := verifiedLoopStmt
    (model rest) b "r17_lane" 32768 (scatterStepBlock count) (scatter17Invariant count) step start.val
    (scatter17StartReady count rest s read)
  let last := scatter17Finish count rest middle (fun _=>store16 plus16) proof
  have finish : Trace (model rest) b (scatterFinishBlock count) middle last.val :=
    ⟨last.property,scatter17FinishSafe count rest middle (fun _=>store16 plus16) proof b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [scatterPieces count]
    exact (first.concat arches).concat finish
  · exact scatter17Observed count rest middle proof

#axiomsClean scatter17StartReady
#axiomsClean scatter17StepSafe
#axiomsClean scatter17StepReady
#axiomsClean scatter17ExecutionAt
theorem scatter17Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vwhere_1") (data : 67108864≤b "candidate_vwhere_2")
    (gathered : ∀ i : Fin 67108864, ((s.mem "candidate_vwhere_2" i.val).read .bf16=store16 minus16 ∨
      (s.mem "candidate_vwhere_2" i.val).read .bf16=store16 plus16))
    (out : 526336≤b "candidate_vscatter_add") :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t ∧
      ∀ i : Fin 526336, t.mem "candidate_vscatter_add" i.val=Cell.mk .bf16 (store16 plus16) :=
  scatter17ExecutionAt 526336 rest s b input data gathered out

#axiomsClean scatter17Execution
end
end VeriTile.Triton.FP.FusedPermutePair
