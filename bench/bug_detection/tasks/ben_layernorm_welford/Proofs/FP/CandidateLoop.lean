import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.CandidateSafety
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Values

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

theorem finish_chunks (rest : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (c : Nat) (positive : 1≤c) (ends : c≤8)
    (s : State Carrier) (fixed : SampleRegisters rows (c*256) s) (sample : SampleMemory s) :
    ∃ t, range (model rest) "chunk" c 8 1 (candidateIteration rows) s=some t ∧
      Safety.rangeSafe (model rest) bounds "chunk" c 8 1 (candidateIteration rows) s ∧
      SampleRegisters rows 2048 t ∧ SampleMemory t := by
  by_cases next : c<8
  · let now := iterate rest rows (c*256) c s fixed
    have registers := iteration_registers rest rows c positive next s fixed sample
    have sameMem : now.val.mem=s.mem := iteration_mem rest rows (c*256) c s fixed
    have data : SampleMemory now.val := by
      constructor
      · intro i
        rw [sameMem]
        exact sample.data i
      · intro i
        rw [sameMem]
        exact sample.weights i
      · intro i
        rw [sameMem]
        exact sample.bias i
    obtain ⟨t,ran,safe,fixedT,dataT⟩ :=
      finish_chunks rest rows bounds hx (c+1) (by omega) (by omega) now.val registers data
    refine ⟨t,?_,?_,fixedT,dataT⟩
    · rw [range.eq_1]
      simpa only [Nat.one_ne_zero,if_false,next,if_true,bind,Option.bind,now.property] using ran
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,next,if_true,now.property]
      exact ⟨iteration_safe rest rows bounds hx c (c*256) next s fixed,safe⟩
  · have done : c=8 := by omega
    subst c
    refine ⟨s,?_,?_,fixed,sample⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 8-c
decreasing_by omega

theorem candidate_run (rest : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (hw : 2048≤bounds "weight") (hb : 2048≤bounds "bias")
    (hy : rows*2048≤bounds "out") (s : State Carrier) (sample : SampleMemory s) :
    ∃ t, run (model rest) (candidateRows rows).surfaceBody s=some t ∧
      Safety.traceSafeList (model rest) bounds (candidateRows rows).surfaceBody s ∧
      ∀ off<rows*2048, t.mem "out" off=Cell.mk .bf16 (value16 positiveOutput) := by
  let first := initialStage rest rows s
  have firstRegs := initial_registers rest rows s sample
  have firstMem : first.val.mem=s.mem := prefix_mem rest rows s
  have firstSample : SampleMemory first.val := by
    constructor
    · intro i; rw [firstMem]; exact sample.data i
    · intro i; rw [firstMem]; exact sample.weights i
    · intro i; rw [firstMem]; exact sample.bias i
  obtain ⟨last,lastRun,lastSafe,lastRegs,lastSample⟩ :=
    finish_chunks rest rows bounds hx 1 (by decide) (by decide) first.val firstRegs firstSample
  have loop_step :
      step (model rest) (.forRangeDyn "chunk" (.constNat 1) (.constNat 8) (.constNat 1)
        (candidateIteration rows)) first.val=some last := by
    simpa only [step,evalOp_unfold,bind,Option.bind] using lastRun
  let endState := finish rest rows 2048 last lastRegs
  refine ⟨endState.val,?_,?_,?_⟩
  · rw [candidate_stages,run_append]
    simpa only [first.property,bind,Option.bind,run,loop_step] using endState.property
  · rw [candidate_stages,Safety.traceSafeList_append]
    refine ⟨prefix_safe rest rows bounds hx hw s,?_⟩
    intro after afterRun
    have id : after=first.val := Option.some.inj (afterRun.symm.trans first.property)
    subst after
    simp only [Safety.traceSafeList,Safety.stepSafe,Safety.safeOp_unfold,evalOp_unfold,loop_step]
    exact ⟨⟨trivial,trivial,trivial,lastSafe⟩,suffix_safe rest rows bounds hx 2048 hb hy last lastRegs⟩
  · intro off within
    exact candidate_output rest rows last lastRegs lastSample off within

#axiomsClean finish_chunks
#axiomsClean candidate_run
end
end VeriTile.Triton.FP.LayerNormWelford
