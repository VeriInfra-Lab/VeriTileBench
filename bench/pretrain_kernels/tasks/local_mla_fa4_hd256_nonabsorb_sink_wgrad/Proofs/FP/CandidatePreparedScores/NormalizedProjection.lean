import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.NormalizedProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.ProjectionExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.NormalizedProjection

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution (append_slice)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace Outside)
open ProjectionPrefix (Input Prepared bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection (preparedRegions transport_prepared)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

private theorem preserves_unwritten (r : RegionName) (i : Nat) (writes : List (RegionName × Nat))
    (absent : r ∉ writes.map Prod.fst) : Outside writes r i := by
  intro window present
  left
  intro same
  exact absent (List.mem_map.mpr ⟨window,present,same.symm⟩)

theorem candidate_normalized (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ prepared final,
      Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 44) s final ∧
      Prepared "candidate_" prepared ∧
      MemoryAs final "candidate_vmul_9" 65536 (fun _ => fp one32) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmm" →
        r ∉ NormalizedQuery.candidateWrites.map Prod.fst → final.mem r i = prepared.mem r i := by
  obtain ⟨prepared,projected,ran,projection,product,frame⟩ :=
    PreparedContinuation.ProjectionExecution.candidate_runs rest s input
  have coefficients : MemoryAs projected "candidate_vto_copy_1" 256 (fun _ => bf one16) := by
    intro i hi
    exact (frame "candidate_vto_copy_1" i (by decide)).trans (projection.queryNorm i hi)
  obtain ⟨final,normalized,result,normalFrame⟩ :=
    NormalizedQuery.candidate_normalizes rest projected product coefficients
  refine ⟨prepared,final,?_,projection,result,?_⟩
  · exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 8) (second := 36)
      ran normalized
  · intro r i outsideProjection outsideNormalization
    exact (normalFrame r i (preserves_unwritten _ _ _ outsideNormalization)).trans
      (frame r i outsideProjection)

#axiomsClean candidate_normalized

attribute [local irreducible] QueryNormalization.Narrow.run in
theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ final,
      Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 49) s final ∧
      Prepared "candidate_" final ∧
      MemoryAs final "candidate_vto_copy_19" 65536 (fun _ => bf one16) := by
  obtain ⟨prepared,normalized,ran,view,values,frame⟩ := candidate_normalized rest s input
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let layout := QueryNormalization.Narrow.candidateLayout
  let narrow := QueryNormalization.Narrow.run layout primitive 65536 normalized
  have safe : Trace (SinkPreparation.model rest) bounds
      (QueryNormalization.Narrow.code layout 65536).surfaceBody normalized narrow.val :=
    ⟨narrow.property, QueryNormalization.Narrow.safe layout primitive 65536 normalized bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have words := QueryNormalization.Narrow.words layout primitive 65536 normalized (Nat.le_refl _) values
  refine ⟨narrow.val,?_,?_,words⟩
  · exact append_slice (body := Kernels.candidate.surfaceBody) (offset := 90) (first := 44) (second := 5)
      ran (QueryNormalization.Narrow.candidate_source ▸ safe)
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "candidate_").all (fun r => decide
        (r ≠ "candidate_vmm" ∧ r ∉ NormalizedQuery.candidateWrites.map Prod.fst ∧
          r ≠ "candidate_vto_copy_19")) = Bool.true := by decide +kernel
    obtain ⟨product,normal,output⟩ := of_decide_eq_true (List.all_eq_true.mp checked r kept)
    exact (QueryNormalization.Narrow.frame layout primitive 65536 normalized r i
      (Or.inl output)).trans (frame r i product normal)

#axiomsClean candidate_ready

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.NormalizedProjection
