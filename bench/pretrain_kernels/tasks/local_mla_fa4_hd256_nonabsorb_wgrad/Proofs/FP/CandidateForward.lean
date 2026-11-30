import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateSecondPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.InitialCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.OutputWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.HeadRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest headLane32 one16)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstPass (keep Probability Mask)
open CandidateFrontSource
open CandidateProbabilityWords (narrowed)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false

abbrev backend (rest : Algebra Word) := projectionModel (witnessRest rest)

private abbrev front := CandidatePrepared.code ++
  (slice donorBody 80 246 ++ slice donorBody 330 52)

private theorem layout (body : List ComputeStmt) :
    slice body 80 57 ++ (slice body 137 44 ++ (slice body 181 70 ++ slice body 251 75)) =
      slice body 80 246 := by
  unfold slice
  rw [← List.drop_drop (i := 70) (j := 181), ← List.take_add]
  rw [← List.drop_drop (i := 44) (j := 137), ← List.take_add]
  rw [← List.drop_drop (i := 57) (j := 80), ← List.take_add]

private theorem target_layout :
    (slice targetBody 0 70 ++ (slice targetBody 70 5 ++ slice targetBody 75 5)) ++
      (slice targetBody 80 246 ++ slice targetBody 326 52) = targetBody.take 378 := rfl

private theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former front (relabel names.symm s) t) :
    Trace M limits (targetBody.take 378) s (relabel names t) := by
  have across := join QueryProjection.correspondence (join KeyProjection.correspondence
    (join HeadRotary.correspondence FirstSoftmax.correspondence))
  have acrossCaps := append (QueryProjection.bounded M) (append (KeyProjection.bounded M)
    (append (HeadRotary.bounded M) (FirstSoftmax.bounded M)))
  have beginSource := join InitialCasts.correspondence (join OutputWeights.correspondence KeyWeights.correspondence)
  have beginCaps := append (InitialCasts.bounded M) (append (OutputWeights.bounded M) (KeyWeights.bounded M))
  rw [← target_layout]
  exact transfer M _ _ s t
    (join beginSource (join (layout donorBody ▸ layout targetBody ▸ across) SecondSoftmax.correspondence))
    (append beginCaps (append (layout donorBody ▸ acrossCaps) (SecondSoftmax.bounded M))) ran

private theorem normalize_input (s : State Word) (input : ReferencePrepared.Input s) :
    ReferencePrepared.Input (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "input0") (by decide +kernel) input.input0,
   source_memory (names := names) (source := "parameter0") (by decide +kernel) input.parameter0,
   source_memory (names := names) (source := "parameter1") (by decide +kernel) input.parameter1,
   source_memory (names := names) (source := "parameter2") (by decide +kernel) input.parameter2,
   source_memory (names := names) (source := "parameter3") (by decide +kernel) input.parameter3,
   source_memory (names := names) (source := "parameter4") (by decide +kernel) input.parameter4,
   source_memory (names := names) (source := "parameter5") (by decide +kernel) input.parameter5,
   source_memory (names := names) (source := "parameter6") (by decide +kernel) input.parameter6⟩

structure Ready (s : State Word) : Prop where
  earlier : Probability s "candidate_vsoftmax"
  later : Probability s "candidate_vsoftmax_1"
  earlierWeights : MemoryAs s "candidate_vto_copy_23" 131072 narrowed
  laterWeights : MemoryAs s "candidate_vto_copy_26" 131072 narrowed
  earlierMask : Mask s "candidate_vgt"
  laterMask : Mask s "candidate_vgt_1"
  values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  firstQuery : MemoryAs s "candidate_vto_copy_21" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  secondQuery : MemoryAs s "candidate_vto_copy_24" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  normalizedKey : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => bf one16)
  outputWeights : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrepared.Input s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 378) s t ∧ Ready t := by
  let b := former
  have fit : Fits b := witness_fits
  obtain ⟨s1, t1, input_candidate_vto_copy, input_candidate_vto_copy_1, input_candidate_vto_copy_2,
    input_candidate_vto_copy_3, input_candidate_vto_copy_4, input_candidate_vto_copy_5,
    input_candidate_vto_copy_6, input_input0⟩ :=
    CandidatePrepared.execute rest (relabel names.symm s) (normalize_input s input)
  obtain ⟨s2,t2,input_candidate_vmm_1,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk2 rest b fit s1 input_candidate_vto_copy input_candidate_vto_copy_1 input_candidate_vto_copy_2 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨s3,t3,input_candidate_vmm_1,input_candidate_vmm_2,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk3 rest b fit s2 input_candidate_vmm_1 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨s4,t4,input_candidate_vcat,input_candidate_vcat_1,input_candidate_vmm_1,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk4 rest b fit s3 input_candidate_vmm_1 input_candidate_vmm_2 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s5,t5,input_candidate_vbmm_1,input_candidate_vcat_2,input_candidate_vcat_3,input_candidate_vto_copy_20,input_candidate_vto_copy_21,input_candidate_vto_copy_6⟩ := candidate_chunk5 rest b fit s4 input_candidate_vcat input_candidate_vcat_1 input_candidate_vmm_1 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s6, t6, earlier, earlierWeights, earlierMask⟩ := CandidateFirstPass.execute rest s5
    input_candidate_vbmm_1 input_candidate_vcat_2 input_candidate_vcat_3 input_candidate_vto_copy_20
    input_candidate_vto_copy_21 input_candidate_vto_copy_6
  obtain ⟨t, t7, later, laterWeights, laterMask, secondQuery⟩ := CandidateSecondPass.execute rest s6
    (keep t6 (by decide +kernel) input_candidate_vcat_2) (keep t6 (by decide +kernel) input_candidate_vcat_3)
  have projections : Trace (backend rest) b (slice donorBody 80 246) s1 s6 :=
    pin (t2.concat (t3.concat (t4.concat (t5.concat t6)))) (by
      simp only [List.append_assoc]
      rfl)
  have executed := transport (backend rest) s t (t1.concat (projections.concat t7))
  have observed : Ready (relabel names t) :=
    ⟨target_memory (names := names) (source := "candidate_vsoftmax") (by decide +kernel)
       (keep t7 (by decide +kernel) earlier),
     target_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) later,
     target_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel)
       (keep t7 (by decide +kernel) earlierWeights),
     target_memory (names := names) (source := "candidate_vto_copy_25") (by decide +kernel) laterWeights,
     target_memory (names := names) (source := "candidate_vgt") (by decide +kernel)
       (keep t7 (by decide +kernel) earlierMask),
     target_memory (names := names) (source := "candidate_vgt_1") (by decide +kernel) laterMask,
     target_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel)
       (keep (t6.concat t7) (by decide +kernel) input_candidate_vbmm_1),
     target_memory (names := names) (source := "candidate_vto_copy_20") (by decide +kernel)
       (keep (t6.concat t7) (by decide +kernel) input_candidate_vto_copy_20),
     target_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) secondQuery,
     target_memory (names := names) (source := "candidate_vto_copy_19") (by decide +kernel)
       (keep (t5.concat (t6.concat t7)) (by decide +kernel) input_candidate_vto_copy_19),
     target_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel)
       (keep (t6.concat t7) (by decide +kernel) input_candidate_vto_copy_6)⟩
  exact ⟨relabel names t, executed, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateForward
