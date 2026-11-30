import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.NormalizedQuery

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace Outside)
open ProjectionPrefix (Input Prepared bounds)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

private def preparedScratch : List String :=
  ["vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
   "vto_copy_5", "vto_copy_6", "vto_copy_14"]

def preparedRegions (scratchPrefix : String) : List RegionName :=
  "input0" :: preparedScratch.map (fun name => ⟨scratchPrefix ++ name⟩)

theorem transport_prepared {scratchPrefix : String} {before after : State Word}
    (ready : Prepared scratchPrefix before)
    (same : ∀ r ∈ preparedRegions scratchPrefix, ∀ i, after.mem r i = before.mem r i) :
    Prepared scratchPrefix after := by
  have scratch (name : String) (present : name ∈ preparedScratch) (i : Nat) :
      after.mem ⟨scratchPrefix ++ name⟩ i = before.mem ⟨scratchPrefix ++ name⟩ i :=
    same _ (List.mem_cons_of_mem _ (List.mem_map_of_mem present)) i
  constructor
  · intro i hi
    exact (same "input0" (List.mem_cons_self) i).trans (ready.tokens i hi)
  · intro i hi
    exact (scratch "vto_copy" (by decide) i).trans (ready.queryWeights i hi)
  · intro i hi
    exact (scratch "vto_copy_1" (by decide) i).trans (ready.queryNorm i hi)
  · intro i hi
    exact (scratch "vto_copy_2" (by decide) i).trans (ready.queryHeads i hi)
  · intro i hi
    exact (scratch "vto_copy_3" (by decide) i).trans (ready.keyWeights i hi)
  · intro i hi
    exact (scratch "vto_copy_4" (by decide) i).trans (ready.keyNorm i hi)
  · intro i hi
    exact (scratch "vto_copy_5" (by decide) i).trans (ready.keyHeads i hi)
  · intro i hi
    exact (scratch "vto_copy_6" (by decide) i).trans (ready.outputWeights i hi)
  · intro i hi
    exact (scratch "vto_copy_14" (by decide) i).trans (ready.sinkLogits i hi)

#axiomsClean transport_prepared

private theorem preserves_unwritten (r : RegionName) (i : Nat) (writes : List (RegionName × Nat))
    (absent : r ∉ writes.map Prod.fst) : Outside writes r i := by
  intro window present
  left
  intro same
  exact absent (List.mem_map.mpr ⟨window,present,same.symm⟩)

theorem original_normalized (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ prepared final,
      Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 143) s final ∧
      Prepared "" prepared ∧
      MemoryAs final "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs final "vmul_9" 65536 (fun _ => fp one32) ∧
      ∀ (r : RegionName) i, r ≠ "vtriu" → r ≠ "vmasked_fill" → r ≠ "vmm" →
        r ∉ NormalizedQuery.originalWrites.map Prod.fst → final.mem r i = prepared.mem r i := by
  obtain ⟨prepared,projected,ran,projection,mask,product,frame⟩ :=
    ProjectionExecution.original_runs rest s input
  have coefficients : MemoryAs projected "vto_copy_1" 256 (fun _ => bf one16) := by
    intro i hi
    exact (frame "vto_copy_1" i (by decide) (by decide) (by decide)).trans
      (projection.queryNorm i hi)
  obtain ⟨final,normalized,result,normalFrame⟩ :=
    NormalizedQuery.original_normalizes rest projected product coefficients
  refine ⟨prepared,final,?_,projection,?_,result,?_⟩
  · change Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take (107 + 36)) s final
    rw [List.take_add]
    exact ran.concat normalized
  · intro i hi
    exact (normalFrame "vmasked_fill" i
      (preserves_unwritten _ _ _ (by decide))).trans (mask i hi)
  · intro r i outsideMask outsideLogits outsideProjection outsideNormalization
    exact (normalFrame r i (preserves_unwritten _ _ _ outsideNormalization)).trans
      (frame r i outsideMask outsideLogits outsideProjection)

theorem candidate_normalized (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ prepared final,
      Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 134) s final ∧
      Prepared "candidate_" prepared ∧
      MemoryAs final "candidate_vmul_9" 65536 (fun _ => fp one32) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmm" →
        r ∉ NormalizedQuery.candidateWrites.map Prod.fst → final.mem r i = prepared.mem r i := by
  obtain ⟨prepared,projected,ran,projection,product,frame⟩ :=
    ProjectionExecution.candidate_runs rest s input
  have coefficients : MemoryAs projected "candidate_vto_copy_1" 256 (fun _ => bf one16) := by
    intro i hi
    exact (frame "candidate_vto_copy_1" i (by decide)).trans (projection.queryNorm i hi)
  obtain ⟨final,normalized,result,normalFrame⟩ :=
    NormalizedQuery.candidate_normalizes rest projected product coefficients
  refine ⟨prepared,final,?_,projection,result,?_⟩
  · change Trace (SinkPreparation.model rest) bounds
      (Kernels.candidate.surfaceBody.take (98 + 36)) s final
    rw [List.take_add]
    exact ran.concat normalized
  · intro r i outsideProjection outsideNormalization
    exact (normalFrame r i (preserves_unwritten _ _ _ outsideNormalization)).trans
      (frame r i outsideProjection)

attribute [local irreducible] QueryNormalization.Narrow.run in
theorem original_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ final,
      Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 148) s final ∧
      Prepared "" final ∧
      MemoryAs final "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs final "vto_copy_19" 65536 (fun _ => bf one16) := by
  obtain ⟨prepared,normalized,ran,view,mask,values,frame⟩ := original_normalized rest s input
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  let layout := QueryNormalization.Narrow.originalLayout
  let narrow := QueryNormalization.Narrow.run layout primitive 65536 normalized
  have safe : Trace (SinkPreparation.model rest) bounds
      (QueryNormalization.Narrow.code layout 65536).surfaceBody normalized narrow.val :=
    ⟨narrow.property, QueryNormalization.Narrow.safe layout primitive 65536 normalized bounds
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have words := QueryNormalization.Narrow.words layout primitive 65536 normalized (Nat.le_refl _) values
  refine ⟨narrow.val,?_,?_,?_,words⟩
  · change Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take (143 + 5)) s narrow.val
    rw [List.take_add, ← QueryNormalization.Narrow.original_source]
    exact ran.concat safe
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "").all (fun r => decide
        (r ≠ "vtriu" ∧ r ≠ "vmasked_fill" ∧ r ≠ "vmm" ∧
         r ∉ NormalizedQuery.originalWrites.map Prod.fst ∧ r ≠ "vto_copy_19")) = Bool.true := by decide +kernel
    obtain ⟨triangle,masked,product,normal,output⟩ :=
      of_decide_eq_true (List.all_eq_true.mp checked r kept)
    exact (QueryNormalization.Narrow.frame layout primitive 65536 normalized r i
      (Or.inl output)).trans (frame r i triangle masked product normal)
  · intro i hi
    exact (QueryNormalization.Narrow.frame QueryNormalization.Narrow.originalLayout primitive 65536
      normalized "vmasked_fill" i (Or.inl (by decide))).trans (mask i hi)

#axiomsClean original_ready

attribute [local irreducible] QueryNormalization.Narrow.run in
theorem candidate_ready (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ final,
      Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 139) s final ∧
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
  · change Trace (SinkPreparation.model rest) bounds
      (Kernels.candidate.surfaceBody.take (134 + 5)) s narrow.val
    rw [List.take_add, ← QueryNormalization.Narrow.candidate_source]
    exact ran.concat safe
  · apply transport_prepared view
    intro r kept i
    have checked : (preparedRegions "candidate_").all (fun r => decide
        (r ≠ "candidate_vmm" ∧ r ∉ NormalizedQuery.candidateWrites.map Prod.fst ∧
          r ≠ "candidate_vto_copy_19")) = Bool.true := by decide +kernel
    obtain ⟨product,normal,output⟩ := of_decide_eq_true (List.all_eq_true.mp checked r kept)
    exact (QueryNormalization.Narrow.frame layout primitive 65536 normalized r i
      (Or.inl output)).trans (frame r i product normal)

#axiomsClean candidate_ready

#axiomsClean original_normalized
#axiomsClean candidate_normalized

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.NormalizedProjection
