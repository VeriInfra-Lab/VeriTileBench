import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.HeadDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.NormalizedProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.HeadProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord witnessRest headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

theorem original_projected (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 156) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) := by
  obtain ⟨ready,prefixTrace,view,mask,norm⟩ := NormalizedProjection.original_ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨t,ran,frame,words⟩ := VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.execute VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.originalLayout primitive bounds ready
    norm view.queryHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take (148 + 8)) s t
    rw [List.take_add, ← VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.original_source]
    exact prefixTrace.concat ran
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "").all (fun r => decide (r ≠ "vmm_1")) = Bool.true := by decide +kernel
    exact frame r i (Or.inl (of_decide_eq_true (List.all_eq_true.mp checked r kept)))
  · intro i hi
    exact (frame "vmasked_fill" i (Or.inl (by decide))).trans (mask i hi)

#axiomsClean original_projected

theorem candidate_projected (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 147) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) := by
  obtain ⟨ready,prefixTrace,view,norm⟩ := NormalizedProjection.candidate_ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨t,ran,frame,words⟩ := VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.execute VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.candidateLayout primitive bounds ready
    norm view.queryHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take (139 + 8)) s t
    rw [List.take_add, ← VeriTile.Triton.FP.HD256NonAbsorbScore.HeadDot.candidate_source]
    exact prefixTrace.concat ran
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "candidate_").all (fun r => decide (r ≠ "candidate_vmm_1")) = Bool.true := by decide +kernel
    exact frame r i (Or.inl (of_decide_eq_true (List.all_eq_true.mp checked r kept)))

#axiomsClean candidate_projected

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.HeadProjection
