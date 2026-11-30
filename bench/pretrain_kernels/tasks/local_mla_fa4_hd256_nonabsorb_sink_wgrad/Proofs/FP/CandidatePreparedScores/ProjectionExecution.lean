import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf sixteen16 initialLatent oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest tokens)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrefix (Input Prepared bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000

theorem candidate_runs (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ prepared result,
      Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 90).take 8) s result ∧
      Prepared "candidate_" prepared ∧
      MemoryAs result "candidate_vmm" 65536 (fun _ => bf sixteen16) ∧
      ∀ (r : RegionName) i, r ≠ "candidate_vmm" → result.mem r i = prepared.mem r i := by
  let prepared := s
  have values := input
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
  exact ⟨prepared, result, QueryDot.candidate_source ▸ projection, values, words,
    fun r i outside => frame r i (Or.inl outside)⟩

#axiomsClean candidate_runs

/-- Join traces that begin at a fixed offset in the registered body. -/
theorem append_slice {M : Algebra Word} {caps : RegionName → Nat} {body : List ComputeStmt}
    {s a t : State Word} {offset first second : Nat}
    (head : Trace M caps ((body.drop offset).take first) s a)
    (tail : Trace M caps ((body.drop (offset + first)).take second) a t) :
    Trace M caps ((body.drop offset).take (first + second)) s t := by
  apply local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames.concatenate_prefix head
  simpa only [List.drop_drop, Nat.add_comm offset first] using tail

#axiomsClean append_slice

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.ProjectionExecution
