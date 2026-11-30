import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidatePrepared

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest sixteen16 one16 queryWord keyWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (former donorBody slice)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7500000
set_option linter.unusedVariables false

/-- The gradient candidate casts the output weights before the key weights. -/
abbrev code : List ComputeStmt :=
  donorBody.take 70 ++ (slice donorBody 75 5 ++ slice donorBody 70 5)

private theorem layout :
    candidate0.surfaceBody ++ (candidate1.surfaceBody ++ (candidate2.surfaceBody ++
      (candidate3.surfaceBody ++ (candidate4.surfaceBody ++ (candidate5.surfaceBody ++
      (candidate6.surfaceBody ++ (candidate7.surfaceBody ++ (candidate8.surfaceBody ++
      (candidate9.surfaceBody ++ (candidate10.surfaceBody ++ (candidate11.surfaceBody ++
      (candidate12.surfaceBody ++ (candidate13.surfaceBody ++
      (candidate15.surfaceBody ++ candidate14.surfaceBody)))))))))))))) = code := rfl

private theorem keep {M : Algebra Word} {part : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M former part s t)
    (frame : part.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i part frame s t ran.ran).trans (data i hi)

theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrepared.Input s) :
    ∃ t, Trace (projectionModel (witnessRest rest)) former code s t ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  let b := former
  have fit : Fits b := witness_fits
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s0,t0,input_candidate_vadd,input_candidate_vadd_1,input_candidate_vmul_2,input_candidate_vmul_3,input_candidate_vmul_5,input_candidate_vmul_6,input_candidate_vto_copy,input_input0⟩ := candidate_chunk0 rest former fit s input.input0 input.parameter0 input.parameter1 input.parameter2 input.parameter3 input.parameter4 input.parameter5 input.parameter6
  obtain ⟨s10, trace10, words10, keep_candidate_vadd_1_10, keep_candidate_vmul_2_10, keep_candidate_vmul_3_10, keep_candidate_vmul_5_10, keep_candidate_vmul_6_10, keep_candidate_vto_copy_10, keep_input0_10⟩ :=
    candidate_cast_step_10 primitive b (fit "candidate_vadd" 256 (by decide)) (fit "candidate_vto_copy_1" 256 (by decide)) s0 input_candidate_vadd input_candidate_vadd_1 input_candidate_vmul_2 input_candidate_vmul_3 input_candidate_vmul_5 input_candidate_vmul_6 input_candidate_vto_copy input_input0
  obtain ⟨s11, trace11, words11, keep_candidate_vadd_1_11, keep_candidate_vmul_3_11, keep_candidate_vmul_5_11, keep_candidate_vmul_6_11, keep_candidate_vto_copy_11, keep_input0_11, keep_candidate_vto_copy_1_11⟩ :=
    candidate_cast_step_11 stageModel b (fit "candidate_vmul_2" 524288 (by decide)) (fit "candidate_vto_copy_2" 524288 (by decide)) s10 words10 keep_candidate_vadd_1_10 keep_candidate_vmul_2_10 keep_candidate_vmul_3_10 keep_candidate_vmul_5_10 keep_candidate_vmul_6_10 keep_candidate_vto_copy_10 keep_input0_10
  obtain ⟨s12, trace12, words12, keep_candidate_vadd_1_12, keep_candidate_vmul_5_12, keep_candidate_vmul_6_12, keep_candidate_vto_copy_12, keep_input0_12, keep_candidate_vto_copy_1_12, keep_candidate_vto_copy_2_12⟩ :=
    candidate_cast_step_12 primitive b (fit "candidate_vmul_3" 163840 (by decide)) (fit "candidate_vto_copy_3" 163840 (by decide)) s11 words11 keep_candidate_vadd_1_11 keep_candidate_vmul_3_11 keep_candidate_vmul_5_11 keep_candidate_vmul_6_11 keep_candidate_vto_copy_11 keep_input0_11 keep_candidate_vto_copy_1_11
  obtain ⟨s13, trace13, words13, keep_candidate_vmul_5_13, keep_candidate_vmul_6_13, keep_candidate_vto_copy_13, keep_input0_13, keep_candidate_vto_copy_1_13, keep_candidate_vto_copy_2_13, keep_candidate_vto_copy_3_13⟩ :=
    candidate_cast_step_13 primitive b (fit "candidate_vadd_1" 256 (by decide)) (fit "candidate_vto_copy_4" 256 (by decide)) s12 words12 keep_candidate_vadd_1_12 keep_candidate_vmul_5_12 keep_candidate_vmul_6_12 keep_candidate_vto_copy_12 keep_input0_12 keep_candidate_vto_copy_1_12 keep_candidate_vto_copy_2_12
  let a := (VeriTile.Triton.FP.HD256NonAbsorbScore.runCandidate15 stageModel 1048576 s13).val
  have outputRun := trace_candidate_cast_15 stageModel b s13 (by decide +kernel) (by decide +kernel)
  have output := VeriTile.Triton.FP.HD256NonAbsorbScore.stageWordsCandidate15 stageModel 1048576 s13
    (by decide) keep_candidate_vmul_6_13
  obtain ⟨t, keyRun, key, _, queryWeight, input0, queryNorm, queryHeads, keyWeight, keyNorm⟩ :=
    candidate_cast_step_14 stageModel b (by decide +kernel) (by decide +kernel) a
      (keep outputRun (by decide +kernel) words13)
      (keep outputRun (by decide +kernel) keep_candidate_vmul_5_13)
      (keep outputRun (by decide +kernel) keep_candidate_vmul_6_13)
      (keep outputRun (by decide +kernel) keep_candidate_vto_copy_13)
      (keep outputRun (by decide +kernel) keep_input0_13)
      (keep outputRun (by decide +kernel) keep_candidate_vto_copy_1_13)
      (keep outputRun (by decide +kernel) keep_candidate_vto_copy_2_13)
      (keep outputRun (by decide +kernel) keep_candidate_vto_copy_3_13)
  have executed := t0.concat (trace10.concat (trace11.concat (trace12.concat
    (trace13.concat (outputRun.concat keyRun)))))
  exact ⟨t, pin executed layout, queryWeight, queryNorm, queryHeads, keyWeight, keyNorm, key,
    keep keyRun (by decide +kernel) output, input0⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidatePrepared
