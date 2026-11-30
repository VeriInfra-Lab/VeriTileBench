import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferencePrepared

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest oldCausalWord sixteen16 one16 queryWord keyWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFrontSource (former donorBody slice)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M former code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

structure Input (s : State Word) : Prop where
  input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))
  parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i))
  parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32)
  parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i))
  parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i))
  parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32)
  parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i))
  parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)

/-- The reference casts the key weights after the causal mask. -/
abbrev code : List ComputeStmt :=
  donorBody.take 70 ++ (slice donorBody 75 5 ++
    (slice donorBody 80 9 ++ slice donorBody 70 5))

private theorem layout :
    original0.surfaceBody ++ (original1.surfaceBody ++ (original2.surfaceBody ++
      (original3.surfaceBody ++ (original4.surfaceBody ++ (original5.surfaceBody ++
      (original6.surfaceBody ++ (original7.surfaceBody ++ (original8.surfaceBody ++
      (original9.surfaceBody ++ (original10.surfaceBody ++ (original11.surfaceBody ++
      (original12.surfaceBody ++ (original13.surfaceBody ++ (original15.surfaceBody ++
      (original16.surfaceBody ++ (original17.surfaceBody ++ original14.surfaceBody)))))))))))))))) = code := rfl

theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (projectionModel (witnessRest rest)) former code s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let b := former
  have fit : Fits b := witness_fits
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s0,t0,input_input0,input_vadd,input_vadd_1,input_vmul_2,input_vmul_3,input_vmul_5,input_vmul_6,input_vto_copy⟩ := original_chunk0 rest former fit s input.input0 input.parameter0 input.parameter1 input.parameter2 input.parameter3 input.parameter4 input.parameter5 input.parameter6
  obtain ⟨s10,trace10,words10,keep_input0_10,keep_vadd_1_10,keep_vmul_2_10,keep_vmul_3_10,keep_vmul_5_10,keep_vmul_6_10,keep_vto_copy_10⟩ :=
    original_cast_step_10 primitive b (fit "vadd" 256 (by decide)) (fit "vto_copy_1" 256 (by decide)) s0 input_input0 input_vadd input_vadd_1 input_vmul_2 input_vmul_3 input_vmul_5 input_vmul_6 input_vto_copy
  obtain ⟨s11,trace11,words11,keep_input0_11,keep_vadd_1_11,keep_vmul_3_11,keep_vmul_5_11,keep_vmul_6_11,keep_vto_copy_11,keep_vto_copy_1_11⟩ :=
    original_cast_step_11 stageModel b (fit "vmul_2" 524288 (by decide)) (fit "vto_copy_2" 524288 (by decide)) s10 words10 keep_input0_10 keep_vadd_1_10 keep_vmul_2_10 keep_vmul_3_10 keep_vmul_5_10 keep_vmul_6_10 keep_vto_copy_10
  obtain ⟨s12,trace12,words12,keep_input0_12,keep_vadd_1_12,keep_vmul_5_12,keep_vmul_6_12,keep_vto_copy_12,keep_vto_copy_1_12,keep_vto_copy_2_12⟩ :=
    original_cast_step_12 primitive b (fit "vmul_3" 163840 (by decide)) (fit "vto_copy_3" 163840 (by decide)) s11 words11 keep_input0_11 keep_vadd_1_11 keep_vmul_3_11 keep_vmul_5_11 keep_vmul_6_11 keep_vto_copy_11 keep_vto_copy_1_11
  obtain ⟨s13,trace13,words13,keep_input0_13,keep_vmul_5_13,keep_vmul_6_13,keep_vto_copy_13,keep_vto_copy_1_13,keep_vto_copy_2_13,keep_vto_copy_3_13⟩ :=
    original_cast_step_13 primitive b (fit "vadd_1" 256 (by decide)) (fit "vto_copy_4" 256 (by decide)) s12 words12 keep_input0_12 keep_vadd_1_12 keep_vmul_5_12 keep_vmul_6_12 keep_vto_copy_12 keep_vto_copy_1_12 keep_vto_copy_2_12
  let a := (VeriTile.Triton.FP.HD256NonAbsorbScore.runOriginal15 stageModel 1048576 s13).val
  let c := (VeriTile.Triton.FP.NonAbsorbWideScore.runOriginal16 primitive 16384 a).val
  let d := (VeriTile.Triton.FP.NonAbsorbWideScore.runOriginal17 primitive 32768 c).val
  have outputRun := trace_original_cast15 stageModel b s13 (by decide +kernel) (by decide +kernel)
  have indexRun := trace_original_cast16 primitive b a (by decide +kernel)
  have maskRun := trace_original_cast17 primitive b c (by decide +kernel) (by decide +kernel)
  have maskIndices := VeriTile.Triton.FP.NonAbsorbWideScore.stageWordsOriginal16 primitive 16384 a (by decide)
  have mask := VeriTile.Triton.FP.NonAbsorbWideScore.stageWordsOriginal17 primitive 32768 c (by decide) maskIndices
  have output := VeriTile.Triton.FP.HD256NonAbsorbScore.stageWordsOriginal15 stageModel 1048576 s13 (by decide) keep_vmul_6_13
  have moved := outputRun.concat (indexRun.concat maskRun)
  obtain ⟨t, keyRun, key, savedInput, _, queryWeight, queryNorm, queryHeads, keyWeight, keyNorm⟩ :=
    original_cast_step_14 stageModel b (by decide +kernel) (by decide +kernel) d
      (keep moved (by decide +kernel) words13)
      (keep moved (by decide +kernel) keep_input0_13)
      (keep moved (by decide +kernel) keep_vmul_5_13)
      (keep moved (by decide +kernel) keep_vmul_6_13)
      (keep moved (by decide +kernel) keep_vto_copy_13)
      (keep moved (by decide +kernel) keep_vto_copy_1_13)
      (keep moved (by decide +kernel) keep_vto_copy_2_13)
      (keep moved (by decide +kernel) keep_vto_copy_3_13)
  have allRun := t0.concat (trace10.concat (trace11.concat (trace12.concat
    (trace13.concat (outputRun.concat (indexRun.concat (maskRun.concat keyRun)))))))
  exact ⟨t, pin allRun layout, savedInput, keep keyRun (by decide +kernel) mask,
    queryWeight, queryNorm, queryHeads, keyWeight, keyNorm, key,
    keep (indexRun.concat (maskRun.concat keyRun)) (by decide +kernel) output⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.ReferencePrepared
