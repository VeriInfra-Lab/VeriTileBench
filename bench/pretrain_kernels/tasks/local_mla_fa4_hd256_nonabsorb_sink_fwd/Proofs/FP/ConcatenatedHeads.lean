import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalQueryHeadExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalKeyHeadExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateQueryHeadExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateKeyHeadExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ConcatenatedHeads

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)
open HeadConcatenationExecution

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

theorem original_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 293) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))) ∧
      MemoryAs t "vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) := by
  obtain ⟨rotated,prefixTrace,view,mask,qInput,values,rope0,rope1⟩ := RotatedHeads.original_ready rest s input
  obtain ⟨q,ranQ,qWords,fsQ⟩ := OriginalQuery.execute rest rotated qInput rope0
  obtain ⟨t,ranK,kWords,fsK⟩ := OriginalKey.execute rest q
    (retain_words fsQ (by decide) values) (retain_words fsQ (by decide) rope1)
  have fs := fsQ.append fsK
  have prefixParts :
      Kernels.original.surfaceBody.take 283 ++
        (((Kernels.original.surfaceBody.drop 283).take 5) ++
          ((Kernels.original.surfaceBody.drop 288).take 5)) =
      Kernels.original.surfaceBody.take 293 := rfl
  refine ⟨t, prefixParts ▸ prefixTrace.concat (ranQ.concat ranK),
    prepared_after_writes view fs (by decide +kernel), ?_, ?_, ?_, kWords⟩
  · exact retain_words fs (by decide) mask
  · exact retain_words fs (by decide) values
  · exact retain_words fsK (by decide) qWords

#axiomsClean original_ready

theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 284) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) := by
  obtain ⟨rotated,prefixTrace,view,qInput,kInput,values,rope0,rope1⟩ := RotatedHeads.candidate_ready rest s input
  obtain ⟨q,ranQ,qWords,fsQ⟩ := CandidateQuery.execute rest rotated qInput rope0
  obtain ⟨t,ranK,kWords,fsK⟩ := CandidateKey.execute rest q
    (retain_words fsQ (by decide) kInput) (retain_words fsQ (by decide) rope1)
  have fs := fsQ.append fsK
  have prefixParts :
      Kernels.candidate.surfaceBody.take 274 ++
        (((Kernels.candidate.surfaceBody.drop 274).take 5) ++
          ((Kernels.candidate.surfaceBody.drop 279).take 5)) =
      Kernels.candidate.surfaceBody.take 284 := rfl
  refine ⟨t, prefixParts ▸ prefixTrace.concat (ranQ.concat ranK),
    prepared_after_writes view fs (by decide +kernel), ?_, ?_, kWords⟩
  · exact retain_words fs (by decide) values
  · exact retain_words fsK (by decide) qWords

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ConcatenatedHeads
