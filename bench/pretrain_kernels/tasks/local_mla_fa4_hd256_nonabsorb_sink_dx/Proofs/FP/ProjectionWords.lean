import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SavedProjectionSource.ProjectQ
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SavedProjectionSource.ProjectK
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SavedProjectionSource.RotaryAndWide
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.CandidateCasts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ProjectionWords
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord keyWord one16 sixteen16 sixteen32 inverse16 headLane headLane32 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input Prepared)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 14000000

open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open SavedProjectionSource (names former limits donorBody targetBody slice)
structure Saved (s : State Word) : Prop where
  queryRaw : MemoryAs s "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyRaw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
structure Wide (s : State Word) : Prop where
  prepared : Prepared "candidate_" s
  raw : Saved s
  values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  queryHeads : MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
  keyHeads : MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  normalizedKey : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16)
  firstQuery : MemoryAs s "candidate_vto_copy_22" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  firstKey : MemoryAs s "candidate_vto_copy_23" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))

theorem execute (op : Algebra Word) (s : State Word) (data : Prepared "candidate_" s) :
    ∃ t, Trace (model op) limits (slice targetBody 90 204) s t ∧ Wide t := by
  let rest := literalRest op
  let b := former
  let s1 := relabel names.symm s
  have fit : Fits b := witness_fits
  have input_input0 := (source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) data.tokens)
  have input_candidate_vto_copy := (source_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel) data.queryWeights)
  have input_candidate_vto_copy_1 := (source_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel) data.queryNorm)
  have input_candidate_vto_copy_2 := (source_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel) data.queryHeads)
  have input_candidate_vto_copy_3 := (source_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel) data.keyWeights)
  have input_candidate_vto_copy_4 := (source_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel) data.keyNorm)
  have input_candidate_vto_copy_5 := (source_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel) data.keyHeads)
  have input_candidate_vto_copy_6 := (source_memory (names := names) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel) data.outputWeights)
  have beforeQuery := input_input0
  have casts := input_candidate_vto_copy
  obtain ⟨s2,t2,input_candidate_vmm_1,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk2 rest b fit s1 input_candidate_vto_copy input_candidate_vto_copy_1 input_candidate_vto_copy_2 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨queryRaw, queryInverse⟩ := local_mla_fa4_hd256_nonabsorb_dx.ProjectionReadback.query_saved rest b fit s1 s2 beforeQuery casts
    (by simpa only [List.append_assoc] using t2)
  have gainAt2 := input_candidate_vto_copy_4
  have beforeKey := input_input0
  have keyWeight := input_candidate_vto_copy_3
  obtain ⟨s3,t3,input_candidate_vmm_1,input_candidate_vmm_2,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk3 rest b fit s2 input_candidate_vmm_1 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨keyRaw, keyInverse⟩ := local_mla_fa4_hd256_nonabsorb_dx.ProjectionReadback.key_saved rest b fit s2 s3 beforeKey keyWeight
    (by simpa only [List.append_assoc] using t3)
  have headsAt3 := input_candidate_vto_copy_5
  obtain ⟨s4,t4,input_candidate_vcat,input_candidate_vcat_1,input_candidate_vmm_1,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk4 rest b fit s3 input_candidate_vmm_1 input_candidate_vmm_2 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s5,t5,input_candidate_vbmm_1,input_candidate_vcat_2,input_candidate_vcat_3,input_candidate_vto_copy_20,input_candidate_vto_copy_21,input_candidate_vto_copy_6⟩ := candidate_chunk5 rest b fit s4 input_candidate_vcat input_candidate_vcat_1 input_candidate_vmm_1 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  have old : Trace (model op) former (slice donorBody 80 204) s1 s5 :=
    pin (t2.concat (t3.concat (t4.concat t5))) (by simp only [List.append_assoc]; rfl)
  have binding : ProgramCorrespondence names (slice donorBody 80 204) (slice targetBody 90 204) := by
    exact (show slice donorBody 80 56 ++ (slice donorBody 136 52 ++ slice donorBody 188 96) = slice donorBody 80 204 by rfl) ▸ (show slice targetBody 90 56 ++ (slice targetBody 146 52 ++ slice targetBody 198 96) = slice targetBody 90 204 by rfl) ▸
      (SavedProjectionSource.join SavedProjectionSource.ProjectQ.correspondence
        (SavedProjectionSource.join SavedProjectionSource.ProjectK.correspondence SavedProjectionSource.RotaryAndWide.correspondence))
  have boundsOk : FP.AbsorbCandidateBounds.Transfers (model op) former (sourceBounds names limits) (slice donorBody 80 204) := by
    exact (show slice donorBody 80 56 ++ (slice donorBody 136 52 ++ slice donorBody 188 96) = slice donorBody 80 204 by rfl) ▸
      (FP.AbsorbCandidateBounds.append (SavedProjectionSource.ProjectQ.bounded (model op))
        (FP.AbsorbCandidateBounds.append (SavedProjectionSource.ProjectK.bounded (model op))
          (SavedProjectionSource.RotaryAndWide.bounded (model op))))
  have run := SavedProjectionSource.transfer (model op) _ _ s s5 binding boundsOk old
  have afterQ := t3.concat (t4.concat t5)
  have afterK := t4.concat t5
  refine ⟨_, run, ⟨⟨keep run (by decide +kernel) data.tokens, keep run (by decide +kernel) data.queryWeights, keep run (by decide +kernel) data.queryNorm, keep run (by decide +kernel) data.queryHeads, keep run (by decide +kernel) data.keyWeights, keep run (by decide +kernel) data.keyNorm, keep run (by decide +kernel) data.keyHeads, keep run (by decide +kernel) data.outputWeights, keep run (by decide +kernel) data.sinkLogits⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact target_memory (names := names) (source := "candidate_vto_copy_16") (by decide +kernel) (keep afterQ (by decide +kernel) queryRaw)
  · exact target_memory (names := names) (source := "candidate_vrsqrt") (by decide +kernel) (keep afterQ (by decide +kernel) queryInverse)
  · exact target_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) (keep afterK (by decide +kernel) keyRaw)
  · exact target_memory (names := names) (source := "candidate_vrsqrt_1") (by decide +kernel) (keep afterK (by decide +kernel) keyInverse)
  · exact target_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) input_candidate_vbmm_1
  · exact target_memory (names := names) (source := "candidate_vcat_2") (by decide +kernel) input_candidate_vcat_2
  · exact target_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel) input_candidate_vcat_3
  · exact target_memory (names := names) (source := "candidate_vto_copy_19") (by decide +kernel) (keep t5 (by decide +kernel) input_candidate_vto_copy_19)
  · exact target_memory (names := names) (source := "candidate_vto_copy_20") (by decide +kernel) input_candidate_vto_copy_20
  · exact target_memory (names := names) (source := "candidate_vto_copy_21") (by decide +kernel) input_candidate_vto_copy_21

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ProjectionWords
