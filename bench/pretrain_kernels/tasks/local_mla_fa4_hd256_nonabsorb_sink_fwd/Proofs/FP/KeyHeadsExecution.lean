import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.NormalizedKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateValueHeads

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyHeadsExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent keyWord oldCausalWord one16 witnessRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 16000000

theorem original_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 213) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))) := by
  obtain ⟨pre,prefixTrace,view,mask,query,latent,normalized⟩ := NormalizedKey.original_ready rest s input
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨t,ran,frame,heads⟩ :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.OriginalKeyHeads.executeWordsOriginal37
      primitive bounds pre normalized view.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,?_,?_,?_,?_,heads⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take (205+8)) s t
    rw [List.take_add]
    exact prefixTrace.concat ran
  · apply transport_prepared view
    intro r present i
    have checked : (preparedRegions "").all (fun r => decide (r ≠ "vmm_3")) = Bool.true := by decide +kernel
    exact frame r i (Or.inl (of_decide_eq_true (List.all_eq_true.mp checked r present)))
  · intro i hi
    exact (frame "vmasked_fill" i (Or.inl (by decide))).trans (mask i hi)
  · intro i hi
    exact (frame "vmm_1" i (Or.inl (by decide))).trans (query i hi)
  · intro i hi
    exact (frame "vmm_2" i (Or.inl (by decide))).trans (latent i hi)

#axiomsClean original_ready

theorem candidate_head_products (rest : Algebra Word) (s : State Word)
    (view : Prepared "candidate_" s)
    (normalized : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 266).take 8) s t ∧
      MemoryAs t "candidate_vbmm" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vbmm" → r ≠ "candidate_vbmm_1" → t.mem r i = s.mem r i := by
  let primitive := witnessRest (SinkPreparation.literalRest rest)
  obtain ⟨keys,keyTrace,keyFrame,keyWords⟩ :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateKeyHeads.executeWordsCandidate49
      primitive bounds s normalized view.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have leftReady : MemoryAs keys "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
    intro i hi
    exact (keyFrame "candidate_vto_copy_21" i (Or.inl (by decide))).trans (normalized i hi)
  have rightReady : MemoryAs keys "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i hi
    exact (keyFrame "candidate_vto_copy_5" i (Or.inl (by decide))).trans (view.keyHeads i hi)
  obtain ⟨t,valueTrace,valueFrame,valueWords⟩ :=
    VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateValueHeads.executeWordsCandidate50
      primitive bounds keys leftReady rightReady (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,?_,valueWords,?_⟩
  · change Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 266).take (4+4)) s t
    rw [List.take_add,List.drop_drop]
    exact keyTrace.concat valueTrace
  · intro i hi
    exact (valueFrame "candidate_vbmm" i (Or.inl (by decide))).trans (keyWords i hi)
  · intro r i outsideKeys outsideValues
    exact (valueFrame r i (Or.inl outsideValues)).trans (keyFrame r i (Or.inl outsideKeys))

#axiomsClean candidate_head_products

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyHeadsExecution
