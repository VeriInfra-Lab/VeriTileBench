import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotatedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.NormalizedKey

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.RotatedHeads

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution (append_slice)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane oldCausalWord one16)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (Input Prepared bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection (preparedRegions transport_prepared)
open KeyNormalization (retain_words)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 184) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vbmm" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vto_copy_21" 65536 (fun _ => bf one16) := by
  obtain ⟨projected,prefixTrace,view,query,latent,normalized⟩ := PreparedContinuation.NormalizedKey.candidate_ready rest s input
  obtain ⟨rotated,ran,ropeQ,ropeK,frame⟩ := RotaryExecution.execute RotaryExecution.candidateLayout rest
    projected RotaryExecution.candidate_fits query latent
  have prepared := local_mla_fa4_hd256_nonabsorb_sink_fwd.RotatedHeads.prepared_after_writes view frame (by decide +kernel)
  have keyInput := retain_words frame (by decide +kernel) normalized
  have queryInput := retain_words frame (by decide +kernel) query
  obtain ⟨t,products,keys,values,keep⟩ := KeyHeadsExecution.candidate_head_products rest rotated prepared keyInput
  refine ⟨t,?_,?_,?_,keys,values,?_,?_,?_⟩
  · have rotatedPrefix :
        Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take (106+70)) s rotated := by

      exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 106) (second := 70)
        prefixTrace (RotaryExecution.candidate_source.symm ▸ ran)
    change Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take (176+8)) s t
    exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 176) (second := 8)
      rotatedPrefix products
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

  · intro i hi
    exact (keep "candidate_vto_copy_21" i (by decide) (by decide)).trans (keyInput i hi)

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.RotatedHeads
