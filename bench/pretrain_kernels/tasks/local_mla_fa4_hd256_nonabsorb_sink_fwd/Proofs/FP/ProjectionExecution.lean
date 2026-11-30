import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CausalMask
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.QueryDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf sixteen16 initialLatent oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest tokens)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000

theorem projection_witness : Input WitnessInput.sample := by
  constructor <;> intro i inside <;> rfl

/-- The exact reference prefix ends with the query matrix multiplication. -/
theorem original_runs (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ prepared result,
      Trace (SinkPreparation.model rest) bounds (Kernels.original.surfaceBody.take 107) s result ∧
      Prepared "" prepared ∧
      MemoryAs result "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs result "vmm" 65536 (fun _ => bf sixteen16) ∧
      ∀ (r : RegionName) i, r ≠ "vtriu" → r ≠ "vmasked_fill" → r ≠ "vmm" →
        result.mem r i = prepared.mem r i := by
  obtain ⟨prepared,setup,values⟩ := ProjectionPrefix.original_prepares rest s input
  obtain ⟨masked,mask,maskWords,maskFrame⟩ := CausalMask.run_causal_mask rest bounds
    prepared (by decide +kernel) (by decide +kernel)
  have inputTokens : MemoryAs masked "input0" 131072 (fun i => bf (tokens i)) := by
    intro i inside
    exact (maskFrame "input0" i (by decide) (by decide)).trans (values.tokens i inside)
  have weights : MemoryAs masked "vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i inside
    have old := values.queryWeights i inside
    change prepared.mem "vto_copy" i = _ at old
    rw [maskFrame "vto_copy" i (by decide) (by decide),old]
    simp only [initialLatent,decide_eq_true_eq]
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  obtain ⟨result,projection,projectFrame,projectWords⟩ :=
    QueryDot.execute QueryDot.originalLayout primitive bounds masked inputTokens weights
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have preparedMask : Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take 99) s masked := by
    change Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take (90 + 9)) s masked
    rw [List.take_add]
    exact setup.concat mask
  have actualProjection : Trace (SinkPreparation.model rest) bounds
      ((Kernels.original.surfaceBody.drop 99).take 8) masked result := by
    rw [← QueryDot.original_source]
    exact projection
  refine ⟨prepared,result,?_,values,?_,projectWords,?_⟩
  · change Trace (SinkPreparation.model rest) bounds
      (Kernels.original.surfaceBody.take (99 + 8)) s result
    rw [List.take_add]
    exact preparedMask.concat actualProjection
  · intro i inside
    exact (projectFrame "vmasked_fill" i (Or.inl (by decide))).trans (maskWords i inside)
  · intro r i outsideMask outsideLogits outsideResult
    exact (projectFrame r i (Or.inl outsideResult)).trans (maskFrame r i outsideMask outsideLogits)

/-- The candidate performs the query multiplication directly after sink preparation. -/
theorem candidate_runs (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ prepared result,
      Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 98) s result ∧
      Prepared "candidate_" prepared ∧
      MemoryAs result "candidate_vmm" 65536 (fun _ => bf sixteen16) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmm" → result.mem r i = prepared.mem r i := by
  obtain ⟨prepared,setup,values⟩ := ProjectionPrefix.candidate_prepares rest s input
  have weights : MemoryAs prepared "candidate_vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i inside
    have old := values.queryWeights i inside
    change prepared.mem "candidate_vto_copy" i = _ at old
    rw [old]
    simp only [initialLatent,decide_eq_true_eq]
  let primitive := projectionRest (witnessRest (SinkPreparation.literalRest rest))
  obtain ⟨result,projection,frame,words⟩ :=
    QueryDot.execute QueryDot.candidateLayout primitive bounds prepared values.tokens weights
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨prepared,result,?_,values,words,fun r i outside => frame r i (Or.inl outside)⟩
  change Trace (SinkPreparation.model rest) bounds
    (Kernels.candidate.surfaceBody.take (90 + 8)) s result
  rw [List.take_add,← QueryDot.candidate_source]
  exact setup.concat projection

#axiomsClean projection_witness
#axiomsClean original_runs
#axiomsClean candidate_runs

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionExecution
