import bench.bug_detection.tasks.moe__s16.Proofs.FP.Token
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (read_word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 8800000
set_option linter.unusedSimpArgs false

def projectionInput (tokens : Nat) := (projectionCode Bool.false tokens tokens).take 4

def projectionTail (packed : Bool) (tokens : Nat) := (projectionCode packed tokens tokens).drop 4

theorem same_gather (packed : Bool) (tokens : Nat) :
    projectionCode packed tokens tokens = projectionInput tokens ++ projectionTail packed tokens := by
  cases packed <;> rfl

def loadedWeights (M : Algebra Carrier) (tokens : Nat) (word : Carrier) : Values Carrier .real [tokens,1] :=
  fun _=>M.fp32Load word

def projectionSetup (M : Algebra Carrier) (tokens : Nat) (word : Carrier) (s : State Carrier) : State Carrier :=
  let rows := s.setReg "rr" .nat [tokens] (fun i=>i.1.val)
  let tokensReg := rows.setReg "tokens" .nat [tokens] (fun i=>i.1.val)
  let loaded := tokensReg.setReg "weight" .real [tokens,1] (loadedWeights M tokens word)
  loaded.setReg "xin" .bf16 [tokens,2048] (xValues tokens s.mem)

theorem projection_input_run (M : Algebra Carrier) (tokens : Nat) (word : Carrier)
    (s : State Carrier) (ready : Axes tokens s) (packed : PackedCells tokens word s.mem) :
    run M (projectionInput tokens) s=some (projectionSetup M tokens word s) := by
  have loadedIndex (j : Fin tokens) : (s.mem "packed_token" j.val).read .nat=j.val := by
    rw [packed.index j.val j.isLt,read_word]
  have loadedWord (j : Fin tokens) : (s.mem "packed_weight" j.val).read .real=word := by
    rw [packed.weight j.val j.isLt,read_word]
  simp [projectionInput,projectionCode,branchBody,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,numeric,bop,Region.cast,ComputeDType.eraseDType,
    State.setReg,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,
    ready.hidden,projectionSetup,loadedWeights,xValues,
    loadedIndex,loadedWord]
  rfl

theorem projection_input_safe (M : Algebra Carrier) (tokens : Nat) (word : Carrier)
    (b : RegionName→Nat) (ht : tokens≤b "packed_token") (hw : tokens≤b "packed_weight")
    (hx : tokens*2048≤b "x") (s : State Carrier) (ready : Axes tokens s)
    (packed : PackedCells tokens word s.mem) :
    Safety.traceSafeList M b (projectionInput tokens) s := by
  have loadedIndex (j : Fin tokens) : (s.mem "packed_token" j.val).read .nat=j.val := by
    rw [packed.index j.val j.isLt,read_word]
  simp [projectionInput,projectionCode,branchBody,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,
    Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    Option.bind,Option.map,numeric,bop,Region.cast,ComputeDType.eraseDType,State.setReg,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,TileShape.axisDim,ready.hidden,loadedIndex]
  refine ⟨?_,?_,?_⟩
  · intro i
    exact lt_of_lt_of_le i.isLt ht
  · intro offsets exactOffsets i _
    cases Option.some.inj exactOffsets
    exact lt_of_lt_of_le i.isLt hw
  · intro i j
    have h := i.isLt
    have q := j.isLt
    exact Nat.lt_of_lt_of_le (by omega) hx

theorem projection_input_trace (M : Algebra Carrier) (tokens : Nat) (word : Carrier)
    (b : RegionName→Nat) (ht : tokens≤b "packed_token") (hw : tokens≤b "packed_weight")
    (hx : tokens*2048≤b "x") (s : State Carrier) (ready : Axes tokens s)
    (packed : PackedCells tokens word s.mem) : Trace M b (projectionInput tokens) s (projectionSetup M tokens word s) :=
  ⟨projection_input_run M tokens word s ready packed, projection_input_safe M tokens word b ht hw hx s ready packed⟩

#axiomsClean same_gather
#axiomsClean projection_input_trace
end
end VeriTile.Triton.FP.MoEPacked
