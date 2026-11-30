import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateProbabilityWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp witnessRest headLane headLane32 predicate causalOff runCandidate61 runCandidate62
    safeCandidate61 safeCandidate62)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (former donorBody slice)
open CandidateProbabilityWords (narrowed query key)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability)

noncomputable section
set_option maxRecDepth 23800
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

abbrev Probability (t : State Word) (region : RegionName) :=
  MemoryAs t region 131072 (fun i => fp (probability (query i) (key i)))

abbrev Mask (t : State Word) (region : RegionName) :=
  MemoryAs t region 16384 (fun i => predicate (causalOff i))

theorem keep {M : Algebra Word} {b : RegionName → Nat} {part : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M b part s t)
    (frame : part.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i part frame s t ran.ran).trans (data i hi)

private theorem layout :
    candidate55.surfaceBody ++ (candidate56.surfaceBody ++ (candidate57.surfaceBody ++
      (candidate58.surfaceBody ++ (candidate59.surfaceBody ++ (candidate60.surfaceBody ++
      ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate61 131072).surfaceBody ++
        (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate62 131072).surfaceBody)))))) =
          slice donorBody 284 42 := rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_20" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_21" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) former (slice donorBody 284 42) s t ∧
      Probability t "candidate_vsoftmax" ∧ MemoryAs t "candidate_vto_copy_22" 131072 narrowed ∧
      Mask t "candidate_vgt" := by
  let b := former
  have fit : Fits b := witness_fits
  obtain ⟨s55,trace55,keep_candidate_vbmm_1_55,keep_candidate_vcat_2_55,keep_candidate_vcat_3_55,keep_candidate_vto_copy_6_55,words55⟩ :=
    candidate_softmax_stage_55 rest b fit s
      mem_candidate_vbmm_1 mem_candidate_vcat_2 mem_candidate_vcat_3 mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 mem_candidate_vto_copy_6
  obtain ⟨s56,trace56,words56,keep_candidate_vbmm_1_56,keep_candidate_vcat_2_56,keep_candidate_vcat_3_56,keep_candidate_vto_copy_6_56⟩ :=
    candidate_softmax_stage_56 rest b fit s55
      keep_candidate_vbmm_1_55 keep_candidate_vcat_2_55 keep_candidate_vcat_3_55 keep_candidate_vto_copy_6_55 words55
  obtain ⟨s57,trace57,words57,keep_candidate_vbmm_1_57,keep_candidate_vcat_2_57,keep_candidate_vcat_3_57,keep_candidate_vto_copy_6_57,keep_candidate_vmul_19_57⟩ :=
    candidate_softmax_stage_57 rest b fit s56
      words56 keep_candidate_vbmm_1_56 keep_candidate_vcat_2_56 keep_candidate_vcat_3_56 keep_candidate_vto_copy_6_56
  obtain ⟨s58,trace58,words58,keep_candidate_vbmm_1_58,keep_candidate_vcat_2_58,keep_candidate_vcat_3_58,keep_candidate_vto_copy_6_58,keep_candidate_vmul_19_58⟩ :=
    candidate_softmax_stage_58 rest b fit s57
      words57 keep_candidate_vbmm_1_57 keep_candidate_vcat_2_57 keep_candidate_vcat_3_57 keep_candidate_vto_copy_6_57 keep_candidate_vmul_19_57
  obtain ⟨s59,trace59,words59,keep_candidate_vbmm_1_59,keep_candidate_vcat_2_59,keep_candidate_vcat_3_59,keep_candidate_vto_copy_6_59,keep_candidate_vmul_19_59⟩ :=
    candidate_softmax_stage_59 rest b fit s58
      words58 keep_candidate_vbmm_1_58 keep_candidate_vcat_2_58 keep_candidate_vcat_3_58 keep_candidate_vto_copy_6_58 keep_candidate_vmul_19_58
  obtain ⟨s60,trace60,words60,keep_candidate_vbmm_1_60,keep_candidate_vcat_2_60,keep_candidate_vcat_3_60,keep_candidate_vto_copy_6_60⟩ :=
    candidate_softmax_stage_60 rest b fit s59
      words59 keep_candidate_vbmm_1_59 keep_candidate_vcat_2_59 keep_candidate_vcat_3_59 keep_candidate_vto_copy_6_59 keep_candidate_vmul_19_59
  let cfg := projectionRest rest
  let M := witnessRest cfg
  let a := (runCandidate61 M 131072 s60).val
  let t := (runCandidate62 M 131072 a).val
  have softmax : Probability a "candidate_vsoftmax" :=
    CandidateProbabilityWords.first_words cfg 131072 s60 words60
  have probabilityRun := (show Trace (projectionModel (witnessRest rest)) b _ s60 a from
    ⟨(runCandidate61 M 131072 s60).property,
      safeCandidate61 M 131072 s60 b (by decide +kernel) (by decide) (by decide +kernel)⟩)
  have narrowRun := (show Trace (projectionModel (witnessRest rest)) b _ a t from
    ⟨(runCandidate62 M 131072 a).property,
      safeCandidate62 M 131072 a b (by decide +kernel) (by decide) (by decide +kernel)⟩)
  have executed := trace55.concat (trace56.concat (trace57.concat (trace58.concat
    (trace59.concat (trace60.concat (probabilityRun.concat narrowRun))))))
  exact ⟨t, pin executed layout, keep narrowRun (by decide +kernel) softmax,
    CandidateProbabilityWords.first_narrowed M 131072 a (by decide) softmax,
    keep (trace60.concat (probabilityRun.concat narrowRun)) (by decide +kernel) words59⟩

#axiomsClean keep
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass
