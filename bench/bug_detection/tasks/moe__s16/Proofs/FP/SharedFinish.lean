import bench.bug_detection.tasks.moe__s16.Proofs.FP.Shared
import bench.bug_detection.tasks.moe__s16.Proofs.FP.DownWords
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile p32 singleWord sparse_dot activation_word
  activationWith matrixScatter read_word)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

theorem shared_store_trace (M : Algebra Carrier) (tokens : Nat)
    (s : State Carrier) (axes : Axes tokens s) (y : Values Carrier .bf16 [tokens,2048])
    (given : s.regs .bf16 [tokens,2048] "shared"=some y)
    (b : RegionName→Nat) (ho : tokens*2048≤b "out") :
    Trace M b (sharedStoreCode tokens) s (writeOutput M tokens y s) := by
  constructor
  · simp [sharedStoreCode,sharedCode,originalTemplate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
      evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,ComputeDType.eraseDType,Region.cast,
      Broadcast.leftIndex,Broadcast.rightIndex,axes.tokensAxis,axes.hidden,given,writeOutput,outputTile,addOutput,
      matrixScatter,store,State.scatter_regs,p32,toFloat,ofFloat,Function.comp_apply] <;> rfl
  · simp [sharedStoreCode,sharedCode,originalTemplate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
      Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
      Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,
      numeric,bop,ComputeDType.eraseDType,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
      axes.tokensAxis,axes.hidden,given]
    constructor
    · intro i j
      have ih := i.isLt
      have jh := j.isLt
      exact Nat.lt_of_lt_of_le (by omega) ho
    · split <;> trivial

private theorem shared_gate_zero (rest : Algebra Carrier) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier)
    (sample : SampleMemory mem) (region : RegionName)
    (zeros : ∀ o, mem region o=Cell.mk .bf16 (value16 zero16)) (row : Fin tokens) (col : Fin 512) :
    castDot (profile rest) (dot16 rest) (xValues tokens mem) (sharedGate mem region) (row,col,PUnit.unit)=value16 zero16 := by
  have right (j : Fin 2048) : sharedGate mem region (j,col,PUnit.unit)=value16 (singleWord zero16 j.val) := by
    simp [sharedGate,zeros,read_word,singleWord]
  have exactWord : wordDot 2048 (fun j=>singleWord one16 j.val) (fun j=>singleWord zero16 j.val)=zero32 :=
    sparse_dot 2047 one16 zero16 zero32 (by decide +kernel) zero_add_zero
  have raw : dot16 rest (xValues tokens mem) (sharedGate mem region) (row,col,PUnit.unit)=value32 zero32 :=
    (ordered_words rest _ _ row col _ _ (x_lane mem sample row) right).trans (congrArg value32 exactWord)
  exact (cast_word rest _ _ (row,col,PUnit.unit) zero32 raw).trans (congrArg value16 narrow_zero)

theorem shared_delta_zero (rest : Algebra Carrier) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier)
    (sample : SampleMemory mem) (row : Fin tokens) :
    sharedDelta (profile rest) (dot16 rest) tokens mem (row,0,PUnit.unit)=value16 zero16 := by
  have activated (j : Fin 512) : sharedAct (profile rest) (dot16 rest) tokens mem (row,j,PUnit.unit)=value16 zero16 := by
    have gate := shared_gate_zero rest tokens mem sample "shared_gate" sample.sharedGate row j
    have up := shared_gate_zero rest tokens mem sample "shared_up" sample.sharedUp row j
    exact (congrArg₂ (activationWith (profile rest)) gate up).trans (activation_word rest Bool.false)
  have zeroDown (j : Fin 512) : sharedDown mem (j,0,PUnit.unit)=value16 zero16 := by
    simp [sharedDown,sample.sharedDown,read_word]
  have raw : dot16 rest (sharedAct (profile rest) (dot16 rest) tokens mem) (sharedDown mem) (row,0,PUnit.unit) =
      value32 zero32 :=
    (ordered_words rest _ _ row (0:Fin 2048) _ _ activated zeroDown).trans
      (congrArg value32 (dot_zero 512))
  exact (cast_word rest _ _ (row,0,PUnit.unit) zero32 raw).trans (congrArg value16 narrow_zero)

theorem shared_trace (rest : Algebra Carrier) (packed : Bool) (tokens : Nat) (present : 0<tokens)
    (b : RegionName→Nat) (valid : Fits tokens b) (s : State Carrier) (ready : SharedReady tokens s)
    (sample : SampleMemory s.mem) (observed : s.mem "out" 0=Cell.mk .bf16 (value16 (resultWord packed))) :
    ∃ t, Trace (profile rest) b (sharedCode tokens) s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord packed)) := by
  let M := profile rest
  let dot := fun {m k n} => @dot16 rest m k n
  have support := MoETopKRenorm.dot16_available rest
  let state := sharedCalc M dot support tokens s ready
  let deltas := sharedDelta M dot tokens s.mem
  have first : Trace M b (sharedCalcCode tokens) s state.val := ⟨state.property,
    shared_calc_safe M dot support tokens s ready b valid⟩
  have axes := shared_calc_axes M dot support tokens s ready
  have result := shared_calc_regs M dot support tokens s ready
  have last := shared_store_trace M tokens state.val axes deltas result b valid.out
  refine ⟨writeOutput M tokens deltas state.val,?_,?_⟩
  · rw [shared_parts]
    exact first.concat last
  · let row : Fin tokens := ⟨0,present⟩
    have written : (writeOutput M tokens deltas state.val).mem "out" 0 =
        Cell.mk .bf16 (addOutput M (outputTile tokens state.val.mem (row,(0:Fin 2048),PUnit.unit))
          (deltas (row,(0:Fin 2048),PUnit.unit))) :=
      output_readback M tokens deltas state.val row (0:Fin 2048)
    have old : outputTile tokens state.val.mem (row,(0:Fin 2048),PUnit.unit)=
        value16 (resultWord packed) := by
      change (state.val.mem "out" 0).read .bf16=_
      rw [shared_calc_memory M dot support tokens s ready,observed,read_word]
    have update : deltas (row,(0:Fin 2048),PUnit.unit)=value16 zero16 :=
      shared_delta_zero rest tokens s.mem sample row
    have keep : addOutput M (value16 (resultWord packed)) (value16 zero16)=value16 (resultWord packed) :=
      exact_accum rest packed 1
    exact written.trans (congrArg (Cell.mk .bf16) ((congrArg₂ (addOutput M) old update).trans keep))

#axiomsClean shared_trace
end
end VeriTile.Triton.FP.MoEPacked
