import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.HeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.NormalizedProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.HeadProjection

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution (append_slice)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord witnessRest headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

theorem candidate_projected (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 57) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) := by
  obtain ⟨ready,prefixTrace,view,norm⟩ := PreparedContinuation.NormalizedProjection.candidate_ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨t,ran,frame,words⟩ := VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.execute VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.candidateLayout primitive bounds ready
    norm view.queryHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take (49 + 8)) s t

    exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 49) (second := 8)
      prefixTrace (VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.candidate_source ▸ ran)
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "candidate_").all (fun r => decide (r ≠ "candidate_vmm_1")) = Bool.true := by decide +kernel
    exact frame r i (Or.inl (of_decide_eq_true (List.all_eq_true.mp checked r kept)))

#axiomsClean candidate_projected

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.HeadProjection
