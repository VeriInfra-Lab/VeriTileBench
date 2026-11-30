import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.HeadProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.KeyProjection

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution (append_slice)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp headLane initialLatent oldCausalWord sixteen32 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

attribute [local irreducible] KeyWiden.run in
theorem candidate_projected (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 70) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32) := by
  obtain ⟨ready,prefixTrace,view,head⟩ := PreparedContinuation.HeadProjection.candidate_projected rest s input
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  have weights : MemoryAs ready KeyDot.candidateLayout.weights 163840
      (fun i => bf (initialLatent (decide (i / 512 < 256 ∧ i % 512 = 0)))) := by
    intro i inside
    simpa only [initialLatent,decide_eq_true_eq] using view.keyWeights i inside
  obtain ⟨projected,ran,frame,words⟩ := KeyDot.execute KeyDot.candidateLayout primitive bounds ready
    view.tokens weights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let widened := KeyWiden.run KeyWiden.candidateLayout primitive 65536 projected
  have wideTrace : Trace (SinkPreparation.model rest) bounds
      (KeyWiden.code KeyWiden.candidateLayout 65536).surfaceBody projected widened.val :=
    ⟨widened.property, KeyWiden.safe KeyWiden.candidateLayout primitive 65536 projected bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have wideWords := KeyWiden.words KeyWiden.candidateLayout primitive 65536 projected (Nat.le_refl _) words
  have keep (r : RegionName) (i : Nat) (projection : r ≠ "candidate_vmm_2")
      (cast : r ≠ "candidate_vto_copy_20") : widened.val.mem r i = ready.mem r i :=
    (KeyWiden.frame KeyWiden.candidateLayout primitive 65536 projected r i (Or.inl cast)).trans
      (frame r i (Or.inl projection))
  refine ⟨widened.val,?_,?_,?_,?_,wideWords⟩
  · have multiplied : Trace (SinkPreparation.model rest) bounds
        ((Kernels.candidate.surfaceBody.drop 90).take (57+8)) s projected := by

      exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 57) (second := 8)
        prefixTrace (KeyDot.candidate_source ▸ ran)
    change Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 90).take ((57+8)+5)) s widened.val

    exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 65) (second := 5)
      multiplied (KeyWiden.candidate_source ▸ wideTrace)
  · apply transport_prepared view
    intro r present i
    have checked : (preparedRegions "candidate_").all (fun r =>
        decide (r ≠ "candidate_vmm_2" ∧ r ≠ "candidate_vto_copy_20")) = Bool.true := by decide +kernel
    obtain ⟨outsideDot, outsideCast⟩ := of_decide_eq_true (List.all_eq_true.mp checked r present)
    exact keep r i outsideDot outsideCast
  · intro i hi
    exact (keep "candidate_vmm_1" i (by decide) (by decide)).trans (head i hi)
  · intro i hi
    exact (KeyWiden.frame KeyWiden.candidateLayout primitive 65536 projected "candidate_vmm_2" i
      (Or.inl (by decide))).trans (words i hi)

#axiomsClean candidate_projected

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.KeyProjection
