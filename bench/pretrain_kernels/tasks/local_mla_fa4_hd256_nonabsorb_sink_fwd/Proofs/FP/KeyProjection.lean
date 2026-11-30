import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.HeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyWiden

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp headLane initialLatent oldCausalWord sixteen32 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)
open NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

attribute [local irreducible] KeyWiden.run in
theorem original_projected (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 169) s t ∧
      Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "vto_copy_20" 65536 (fun _ => fp sixteen32) := by
  obtain ⟨ready,prefixTrace,view,mask,head⟩ := HeadProjection.original_projected rest s input
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  have weights : MemoryAs ready KeyDot.originalLayout.weights 163840
      (fun i => bf (initialLatent (decide (i / 512 < 256 ∧ i % 512 = 0)))) := by
    intro i inside
    simpa only [initialLatent,decide_eq_true_eq] using view.keyWeights i inside
  obtain ⟨projected,ran,frame,words⟩ := KeyDot.execute KeyDot.originalLayout primitive bounds ready
    view.tokens weights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let widened := KeyWiden.run KeyWiden.originalLayout primitive 65536 projected
  have wideTrace : Trace (SinkPreparation.model rest) bounds
      (KeyWiden.code KeyWiden.originalLayout 65536).surfaceBody projected widened.val :=
    ⟨widened.property, KeyWiden.safe KeyWiden.originalLayout primitive 65536 projected bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have wideWords := KeyWiden.words KeyWiden.originalLayout primitive 65536 projected (Nat.le_refl _) words
  have keep (r : RegionName) (i : Nat) (projection : r ≠ "vmm_2")
      (cast : r ≠ "vto_copy_20") : widened.val.mem r i = ready.mem r i :=
    (KeyWiden.frame KeyWiden.originalLayout primitive 65536 projected r i (Or.inl cast)).trans
      (frame r i (Or.inl projection))
  refine ⟨widened.val,?_,?_,?_,?_,?_,wideWords⟩
  · have multiplied : Trace (SinkPreparation.model rest) bounds
        (Kernels.original.surfaceBody.take (156+8)) s projected := by
      rw [List.take_add, ← KeyDot.original_source]
      exact prefixTrace.concat ran
    change Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take ((156+8)+5)) s widened.val
    rw [List.take_add, ← KeyWiden.original_source]
    exact multiplied.concat wideTrace
  · apply transport_prepared view
    intro r present i
    have checked : (preparedRegions "").all (fun r =>
        decide (r ≠ "vmm_2" ∧ r ≠ "vto_copy_20")) = Bool.true := by decide +kernel
    obtain ⟨outsideDot, outsideCast⟩ := of_decide_eq_true (List.all_eq_true.mp checked r present)
    exact keep r i outsideDot outsideCast
  · intro i hi
    exact (keep "vmasked_fill" i (by decide) (by decide)).trans (mask i hi)
  · intro i hi
    exact (keep "vmm_1" i (by decide) (by decide)).trans (head i hi)
  · intro i hi
    exact (KeyWiden.frame KeyWiden.originalLayout primitive 65536 projected "vmm_2" i
      (Or.inl (by decide))).trans (words i hi)

#axiomsClean original_projected

attribute [local irreducible] KeyWiden.run in
theorem candidate_projected (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 160) s t ∧
      Prepared "candidate_" t ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32) := by
  obtain ⟨ready,prefixTrace,view,head⟩ := HeadProjection.candidate_projected rest s input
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
        (Kernels.candidate.surfaceBody.take (147+8)) s projected := by
      rw [List.take_add, ← KeyDot.candidate_source]
      exact prefixTrace.concat ran
    change Trace (SinkPreparation.model rest) bounds
      (Kernels.candidate.surfaceBody.take ((147+8)+5)) s widened.val
    rw [List.take_add, ← KeyWiden.candidate_source]
    exact multiplied.concat wideTrace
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyProjection
