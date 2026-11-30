import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedKey

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent oldCausalWord one16 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open NormalizedProjection (preparedRegions transport_prepared)
open KeyNormalization (capacity retain_words)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 16000000

theorem original_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 205) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "vto_copy_21" 65536 (fun _ => bf one16) := by
  obtain ⟨projected,prefixTrace,view,mask,heads,latent,widened⟩ :=
    KeyProjection.original_projected rest s input
  let layout := KeyNormalization.originalLayout
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  obtain ⟨t,ran,words,frame⟩ := KeyNormalization.execute layout primitive bounds
    (by decide +kernel) projected widened view.keyNorm
  refine ⟨t,?_,?_,?_,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take (169+36)) s t
    rw [List.take_add, KeyNormalization.original_source]
    exact prefixTrace.concat ran
  · apply transport_prepared view
    intro r present i
    have checked : (preparedRegions "").all (fun r =>
        decide (r ∉ (KeyNormalization.writes layout).map Prod.fst)) = Bool.true := by decide +kernel
    apply frame r i
    intro port written
    left
    intro same
    exact of_decide_eq_true (List.all_eq_true.mp checked r present)
      (List.mem_map.mpr ⟨port,written,same.symm⟩)
  · exact retain_words frame (by decide +kernel) mask
  · exact retain_words frame (by decide +kernel) heads
  · exact retain_words frame (by decide +kernel) latent

#axiomsClean original_ready

theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 196) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
  obtain ⟨projected,prefixTrace,view,heads,latent,widened⟩ :=
    KeyProjection.candidate_projected rest s input
  let layout := KeyNormalization.candidateLayout
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  obtain ⟨t,ran,words,frame⟩ := KeyNormalization.execute layout primitive bounds
    (by decide +kernel) projected widened view.keyNorm
  refine ⟨t,?_,?_,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take (160+36)) s t
    rw [List.take_add, KeyNormalization.candidate_source]
    exact prefixTrace.concat ran
  · apply transport_prepared view
    intro r present i
    have checked : (preparedRegions "candidate_").all (fun r =>
        decide (r ∉ (KeyNormalization.writes layout).map Prod.fst)) = Bool.true := by decide +kernel
    apply frame r i
    intro port written
    left
    intro same
    exact of_decide_eq_true (List.all_eq_true.mp checked r present)
      (List.mem_map.mpr ⟨port,written,same.symm⟩)
  · exact retain_words frame (by decide +kernel) heads
  · exact retain_words frame (by decide +kernel) latent

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedKey
