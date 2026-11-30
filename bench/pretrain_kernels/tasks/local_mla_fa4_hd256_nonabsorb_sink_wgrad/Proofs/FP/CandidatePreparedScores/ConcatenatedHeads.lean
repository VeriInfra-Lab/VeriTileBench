import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ConcatenatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.RotatedHeads

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ConcatenatedHeads

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord one16)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)
open HeadConcatenationExecution

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 194) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
  obtain ⟨rotated,prefixTrace,view,qInput,kInput,values,rope0,rope1,norm⟩ := PreparedContinuation.RotatedHeads.candidate_ready rest s input
  obtain ⟨q,ranQ,qWords,fsQ⟩ := CandidateQuery.execute rest rotated qInput rope0
  obtain ⟨t,ranK,kWords,fsK⟩ := CandidateKey.execute rest q
    (retain_words fsQ (by decide) kInput) (retain_words fsQ (by decide) rope1)
  have fs := fsQ.append fsK
  have prefixParts :
      ((Kernels.candidate.surfaceBody.drop 90).take 184) ++
        (((Kernels.candidate.surfaceBody.drop 274).take 5) ++
          ((Kernels.candidate.surfaceBody.drop 279).take 5)) =
      ((Kernels.candidate.surfaceBody.drop 90).take 194) := rfl
  refine ⟨t, prefixParts ▸ prefixTrace.concat (ranQ.concat ranK),
    prepared_after_writes view fs (by decide +kernel), ?_, ?_, kWords, ?_⟩
  · exact retain_words fs (by decide) values
  · exact retain_words fsK (by decide) qWords

  · exact retain_words fs (by decide) norm

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ConcatenatedHeads
