import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WideConcatenatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.FirstMaskScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateFirstScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores (runScoreCandidate55)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open RotaryExecution (one_write)
open RotatedHeads (prepared_after_writes)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 22000000

theorem ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 320) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) := by
  obtain ⟨heads,prefixTrace,view,values,q,k,left,right⟩ := WideConcatenatedHeads.ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨dot,dotTrace,dotFrame,score⟩ := runScoreCandidate55 primitive bounds heads left right
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t,maskTrace,masked,maskFrames⟩ := CandidateScores.FirstMask.execute rest dot score
  have written : Frames (([("candidate_vbmm_2",131072)] : List (RegionName × Nat)) ++ CandidateScores.FirstMask.writes) heads t :=
    (one_write dotFrame).append maskFrames
  refine ⟨t,?_,?_,?_,?_,?_,masked⟩
  · have dotPrefix : Trace (SinkPreparation.model rest) bounds
        (Kernels.candidate.surfaceBody.take (294+4)) s dot := by
      rw [List.take_add]
      exact prefixTrace.concat dotTrace
    change Trace (SinkPreparation.model rest) bounds
      (Kernels.candidate.surfaceBody.take (298+22)) s t
    rw [List.take_add]
    exact dotPrefix.concat maskTrace
  · exact prepared_after_writes view written (by decide +kernel)
  · exact retain_words written (by decide +kernel) values
  · exact retain_words written (by decide +kernel) q
  · exact retain_words written (by decide +kernel) k

#axiomsClean ready
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateFirstScores
