import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyHeadsExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotatedHeads

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open NormalizedProjection (preparedRegions transport_prepared)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

theorem prepared_after_writes {scratchPrefix : String} {writes : List (RegionName × Nat)}
    {s t : State Word} (before : Prepared scratchPrefix s) (frame : Frames writes s t)
    (preserved : (preparedRegions scratchPrefix).all
      (fun r => decide (r ∉ writes.map Prod.fst)) = Bool.true) :
    Prepared scratchPrefix t := by
  apply transport_prepared before
  intro r present i
  apply frame r i
  intro write authorized
  left
  intro changed
  exact of_decide_eq_true (List.all_eq_true.mp preserved r present)
    (List.mem_map.mpr ⟨write,authorized,changed.symm⟩)

theorem original_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 283) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0)))) ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_1" 16384 (fun _ => bf plus16) := by
  obtain ⟨projected,prefixTrace,view,mask,query,latent,key⟩ := KeyHeadsExecution.original_ready rest s input
  obtain ⟨t,ran,ropeQ,ropeK,frame⟩ := RotaryExecution.execute RotaryExecution.originalLayout rest
    projected RotaryExecution.original_fits query latent
  refine ⟨t,?_,?_,?_,?_,?_,ropeQ,ropeK⟩
  · change Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take (213+70)) s t
    rw [List.take_add, RotaryExecution.original_source]
    exact prefixTrace.concat ran
  · exact prepared_after_writes view frame (by decide +kernel)
  · exact retain_words frame (by decide +kernel) mask
  · exact retain_words frame (by decide +kernel) query
  · exact retain_words frame (by decide +kernel) key

#axiomsClean original_ready

theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 274) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vbmm" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  obtain ⟨projected,prefixTrace,view,query,latent,normalized⟩ := NormalizedKey.candidate_ready rest s input
  obtain ⟨rotated,ran,ropeQ,ropeK,frame⟩ := RotaryExecution.execute RotaryExecution.candidateLayout rest
    projected RotaryExecution.candidate_fits query latent
  have prepared := prepared_after_writes view frame (by decide +kernel)
  have keyInput := retain_words frame (by decide +kernel) normalized
  have queryInput := retain_words frame (by decide +kernel) query
  obtain ⟨t,products,keys,values,keep⟩ := KeyHeadsExecution.candidate_head_products rest rotated prepared keyInput
  refine ⟨t,?_,?_,?_,keys,values,?_,?_⟩
  · have rotatedPrefix :
        Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take (196+70)) s rotated := by
      rw [List.take_add, RotaryExecution.candidate_source]
      exact prefixTrace.concat ran
    change Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take (266+8)) s t
    rw [List.take_add]
    exact rotatedPrefix.concat products
  · apply transport_prepared prepared
    intro r present i
    have check : (preparedRegions "candidate_").all
        (fun r => decide (r ≠ "candidate_vbmm" ∧ r ≠ "candidate_vbmm_1")) = Bool.true := by decide +kernel
    obtain ⟨notKeys,notValues⟩ := of_decide_eq_true (List.all_eq_true.mp check r present)
    exact keep r i notKeys notValues
  · intro i hi
    exact (keep "candidate_vmm_1" i (by decide) (by decide)).trans (queryInput i hi)
  · intro i hi
    exact (keep "candidate_vcat" i (by decide) (by decide)).trans (ropeQ i hi)
  · intro i hi
    exact (keep "candidate_vcat_1" i (by decide) (by decide)).trans (ropeK i hi)

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotatedHeads
