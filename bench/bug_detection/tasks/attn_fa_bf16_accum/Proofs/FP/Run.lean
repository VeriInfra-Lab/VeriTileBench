import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Loop

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (profile dot16 dot16_available)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem seq_run (M : Algebra Carrier) (front back : List ComputeStmt)
    (s t u : State Carrier) (first : run M front s=some t) (second : run M back t=some u) :
    run M (front++back) s=some u := by
  rw [run_append,first]
  exact second

theorem seq_safe (M : Algebra Carrier) (bounds : RegionName → Nat) (front back : List ComputeStmt)
    (s t : State Carrier) (first : run M front s=some t)
    (frontSafe : Safety.traceSafeList M bounds front s) (backSafe : Safety.traceSafeList M bounds back t) :
    Safety.traceSafeList M bounds (front++back) s := by
  rw [Safety.traceSafeList_append]
  refine ⟨frontSafe,?_⟩
  intro t' ran
  have equal := Option.some.inj (ran.symm.trans first)
  subst t'
  exact backSafe

def naturalLoop (idx : RegName) (n : Nat) (code : List ComputeStmt) : ComputeStmt :=
  .forRangeDyn idx (.constNat 0) (.constNat n) (.constNat 1) code

theorem range_run (M : Algebra Carrier) (idx : RegName) (n : Nat) (code : List ComputeStmt)
    (s t : State Carrier) (executed : range M idx 0 n 1 code s=some t) :
    run M [naturalLoop idx n code] s=some t := by
  simp only [naturalLoop,run,step,evalOp_unfold,bind,Option.bind,executed]

theorem range_safe (M : Algebra Carrier) (bounds : RegionName → Nat) (idx : RegName) (n : Nat)
    (code : List ComputeStmt) (s : State Carrier) (safe : Safety.rangeSafe M bounds idx 0 n 1 code s) :
    Safety.traceSafeList M bounds [naturalLoop idx n code] s := by
  rw [Safety.traceSafeList_cons]
  refine ⟨?_,?_⟩
  · simpa [naturalLoop,Safety.stepSafe,evalOp_unfold,Safety.safeOp.eq_def] using safe
  · intro t _
    simp [Safety.traceSafeList]

theorem head_range_one (M : Algebra Carrier) (bounds : RegionName → Nat) (code : List ComputeStmt)
    (s t : State Carrier) (executed : run M code (s.setReg "head" .nat [] (fun _=>0))=some t)
    (safe : Safety.traceSafeList M bounds code (s.setReg "head" .nat [] (fun _=>0))) :
    run M [naturalLoop "head" 1 code] s=some t ∧
      Safety.traceSafeList M bounds [naturalLoop "head" 1 code] s := by
  constructor
  · apply range_run
    have endRun : range M "head" 1 1 1 code t=some t := by rw [range.eq_1]; simp
    rw [range.eq_1]
    simp only [Nat.one_ne_zero,if_false,Nat.zero_lt_one,if_true,executed,bind,Option.bind,Nat.zero_add,endRun]
  · apply range_safe
    have endSafe : Safety.rangeSafe M bounds "head" 1 1 1 code t := by rw [Safety.rangeSafe.eq_1]; simp
    rw [Safety.rangeSafe.eq_1]
    simp only [Nat.one_ne_zero,if_false,Nat.zero_lt_one,if_true,executed,Nat.zero_add]
    exact ⟨safe,endSafe⟩

abbrev outputOffset := 256

theorem original_head (rest : Algebra Carrier) (n : Nat) (bounds : RegionName → Nat)
    (hq : (n+3)*width≤bounds "q") (hk : (n+3)*width≤bounds "k")
    (hv : (n+3)*width≤bounds "v") (hy : (n+3)*width≤bounds "out")
    (s : State Carrier) (ready : Ready rest (n+3) s) (sample : SampleMemory s.mem) :
    ∃ t, run (profile rest) (headBody Bool.false (n+3) width) (s.setReg "head" .nat [] (fun _=>0))=some t ∧
      Safety.traceSafeList (profile rest) bounds (headBody Bool.false (n+3) width) (s.setReg "head" .nat [] (fun _=>0)) ∧
      t.mem "out" outputOffset=Cell.mk .bf16 (value16 (FP.Value.ofBits .bf16 0x3e2d)) := by
  let p := scoresStage rest (n+3) (by omega) s ready
  have pRegs : ProbabilityRegisters rest (n+3) p.val := scores_registers rest (n+3) (by omega) s ready
  have inputs : SampleMemory p.val.mem := by rw [scores_memory]; exact sample
  let last := originalStage rest (n+3) p.val pRegs
  have startSafe := scores_safe rest (n+3) (by omega) bounds hq hk s ready
  have endSafe := original_safe rest (n+3) bounds hv hy p.val pRegs
  have word := original_written rest (n+3) p.val pRegs (focus n)
  change last.val.mem "out" outputOffset=Cell.mk .bf16 (originalResult rest (n+3) p.val.mem (focus n)) at word
  refine ⟨last.val,?_,?_,word.trans (congrArg (Cell.mk .bf16) (selected_original rest n p.val.mem inputs))⟩
  · rw [original_code]
    exact seq_run _ _ _ _ _ _ p.property last.property
  · rw [original_code]
    exact seq_safe _ _ _ _ _ _ p.property startSafe endSafe

theorem candidate_head (rest : Algebra Carrier) (n : Nat) (bounds : RegionName → Nat)
    (hq : (n+3)*width≤bounds "q") (hk : (n+3)*width≤bounds "k")
    (hv : (n+3)*width≤bounds "v") (hy : (n+3)*width≤bounds "out")
    (hp : (n+3)*(n+3)≤bounds "probabilities")
    (s : State Carrier) (ready : Ready rest (n+3) s) (sample : SampleMemory s.mem) :
    ∃ t, run (profile rest) (headBody Bool.true (n+3) width) (s.setReg "head" .nat [] (fun _=>0))=some t ∧
      Safety.traceSafeList (profile rest) bounds (headBody Bool.true (n+3) width) (s.setReg "head" .nat [] (fun _=>0)) ∧
      t.mem "out" outputOffset=Cell.mk .bf16 (value16 roundedOutput) := by
  let p := scoresStage rest (n+3) (by omega) s ready
  have pRegs : ProbabilityRegisters rest (n+3) p.val := scores_registers rest (n+3) (by omega) s ready
  have inputs : SampleMemory p.val.mem := by rw [scores_memory]; exact sample
  let first := initStage rest (n+3) p.val pRegs
  have firstRegs := init_registers rest (n+3) p.val pRegs
  have stored := stored_rows rest n p.val pRegs inputs
  obtain ⟨t,acc,finalRegs,word,executed,safe⟩ := key_loop rest n 0 (by omega) bounds hv hp first.val
    (zeroAccumulator rest (n+3)) firstRegs stored (initial_word rest n)
  let last := finishStage rest (n+3) t acc finalRegs
  have written := candidate_written rest (n+3) t acc finalRegs (focus n)
  change last.val.mem "out" outputOffset=Cell.mk .bf16 (acc (focus n)) at written
  refine ⟨last.val,?_,?_,written.trans (congrArg (Cell.mk .bf16) word)⟩
  · rw [candidate_code]
    refine seq_run _ _ _ _ _ _ p.property (seq_run _ _ _ _ _ _ first.property ?_)
    change run (profile rest) ([naturalLoop "key" (n+3) (keyCode (n+3) width)]++candidateFinish (n+3) width)
      first.val=some last.val
    exact seq_run _ _ _ _ _ _ (range_run _ _ _ _ _ _ executed) last.property
  · rw [candidate_code]
    refine seq_safe _ _ _ _ _ _ p.property (scores_safe rest (n+3) (by omega) bounds hq hk s ready) ?_
    refine seq_safe _ _ _ _ _ _ first.property (init_safe rest (n+3) bounds hp p.val pRegs) ?_
    change Safety.traceSafeList (profile rest) bounds ([naturalLoop "key" (n+3) (keyCode (n+3) width)]++
      candidateFinish (n+3) width) first.val
    exact seq_safe _ _ _ _ _ _ (range_run _ _ _ _ _ _ executed) (range_safe _ _ _ _ _ _ safe)
      (finish_safe rest (n+3) bounds hy t acc finalRegs)

theorem run_source (rest : Algebra Carrier) (flag : Bool) (n : Nat) (bounds : RegionName → Nat)
    (hq : (n+3)*width≤bounds "q") (hk : (n+3)*width≤bounds "k")
    (hv : (n+3)*width≤bounds "v") (hy : (n+3)*width≤bounds "out")
    (hp : (n+3)*(n+3)≤bounds "probabilities") (s : State Carrier) (sample : SampleMemory s.mem) :
    ∃ t, run (profile rest) (source flag (n+3) width).surfaceBody s=some t ∧
      Safety.traceSafeList (profile rest) bounds (source flag (n+3) width).surfaceBody s ∧
      t.mem "out" outputOffset=Cell.mk .bf16
        (value16 (if flag then roundedOutput else FP.Value.ofBits .bf16 0x3e2d)) := by
  let first := Generic.setupExecution (profile rest) (dot16 rest) (dot16_available rest) (n+3) width s
  have ready := Generic.setup_ready (profile rest) (dot16 rest) (dot16_available rest) (n+3) width s
  have inputs : SampleMemory first.val.mem := by rw [setup_mem]; exact sample
  have useHead : ∃ t,
      run (profile rest) (headBody flag (n+3) width) (first.val.setReg "head" .nat [] (fun _=>0))=some t ∧
      Safety.traceSafeList (profile rest) bounds (headBody flag (n+3) width)
        (first.val.setReg "head" .nat [] (fun _=>0)) ∧
      t.mem "out" outputOffset=Cell.mk .bf16
        (value16 (if flag then roundedOutput else FP.Value.ofBits .bf16 0x3e2d)) := by
    cases flag
    · exact original_head rest n bounds hq hk hv hy first.val ready inputs
    · exact candidate_head rest n bounds hq hk hv hy hp first.val ready inputs
  obtain ⟨t,ran,safe,word⟩ := useHead
  obtain ⟨ranHead,safeHead⟩ := head_range_one (profile rest) bounds (headBody flag (n+3) width) first.val t ran safe
  refine ⟨t,?_,?_,word⟩
  · rw [source_code]
    exact seq_run _ _ _ _ _ _ first.property ranHead
  · rw [source_code]
    exact seq_safe _ _ _ _ _ _ first.property (setup_safe rest (n+3) bounds s) safeHead

#axiomsClean run_source
end
end VeriTile.Triton.FP.AttentionBF16Accum
