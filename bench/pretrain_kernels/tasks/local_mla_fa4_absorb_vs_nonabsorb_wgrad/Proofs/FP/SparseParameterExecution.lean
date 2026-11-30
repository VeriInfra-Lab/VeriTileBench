import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateParameters
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparsePrepare.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseParameterExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseCandidateParameters (Inputs Prepared)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 15000000
attribute [local irreducible] relabel Transfers

private abbrev candidateNames := CandidateSparsePrepare.names
private abbrev referenceNames := ReferenceSparsePrepare.names

theorem sample_inputs (s : State Word) (cells : s.mem = SparseUpstream.sample.mem) : Inputs s := by
  constructor <;> intro i bound <;> rw [cells] <;> rfl

private theorem pull (names : Renaming) (s : State Word)
    (wq : names.regions "parameter0" = "parameter0")
    (gq : names.regions "parameter1" = "parameter1")
    (pq : names.regions "parameter2" = "parameter2")
    (wk : names.regions "parameter3" = "parameter3")
    (gk : names.regions "parameter4" = "parameter4")
    (pk : names.regions "parameter5" = "parameter5")
    (wo : names.regions "parameter6" = "parameter6")
    (input0 : names.regions "input0" = "input0")
    (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory wq input.wq, source_memory gq input.gq, source_memory pq input.projQ,
   source_memory wk input.wk, source_memory gk input.gk, source_memory pk input.projK,
   source_memory wo input.wo, source_memory input0 input.tokens⟩

private theorem layout :
    CandidateSparsePrepare.slice Kernels.candidate.surfaceBody 0 70 ++
      (CandidateSparsePrepare.slice Kernels.candidate.surfaceBody 70 5 ++
       CandidateSparsePrepare.slice Kernels.candidate.surfaceBody 75 5) =
      Kernels.candidate.surfaceBody.take 80 := rfl

attribute [local irreducible] Kernels.original Kernels.candidate in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 80) s t ∧
      Prepared "candidate_" (relabel candidateNames.symm t) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf (SparseGradientProjection.projectedWeight i)) := by
  open CandidateSparsePrepare in
    obtain ⟨t, ran, prepared⟩ := SparseCandidateParameters.prepare rest (relabel names.symm s)
      (pull names s rfl rfl rfl rfl rfl rfl rfl rfl input)
    let M := model (witnessRest rest)
    have traced := transfer M _ _ s t
      (join Initial.correspondence (join OutputWeight.correspondence KeyWeight.correspondence))
      (append (Initial.bounded M) (append (OutputWeight.bounded M) (KeyWeight.bounded M))) ran
    have back := relabel_inverse names.symm t
    exact ⟨relabel names t, pin traced layout, back.symm ▸ prepared,
      target_memory (names := names) (by decide +kernel) prepared.outputWeight⟩

attribute [local irreducible] Kernels.original Kernels.candidate in
theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model (witnessRest rest)) BufferBounds.bounds (Kernels.original.surfaceBody.take 80) s t ∧
      Prepared "candidate_" (relabel candidateNames.symm (relabel referenceNames.symm t)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf (SparseGradientProjection.projectedWeight i)) := by
  open ReferenceSparsePrepare in
    obtain ⟨t, ran, words, weight⟩ := candidate rest (relabel names.symm s)
      (pull names s rfl rfl rfl rfl rfl rfl rfl rfl input)
    have moved := Block.transport (model (witnessRest rest)) s t ran
    have back := relabel_inverse names.symm t
    exact ⟨relabel names t, moved, back.symm ▸ words,
      target_memory (names := names) (by decide +kernel) weight⟩

#axiomsClean sample_inputs
#axiomsClean candidate
#axiomsClean original

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseParameterExecution
