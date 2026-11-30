import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionCandidate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ProjectionRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs Prepared)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

abbrev backend (rest : Algebra Word) := model (witnessRest (AngleWords.profile rest))

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 80) s t ∧ Prepared "" t := by
  obtain ⟨t, ran, data⟩ := ProjectionOriginal.execute (AngleWords.profile rest) s input
  exact ⟨t, OriginalProjectionSource.transfer (backend rest) ran, data⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 80) s t ∧ Prepared "candidate_" t := by
  obtain ⟨t, ran, data⟩ := ProjectionCandidate.execute (AngleWords.profile rest) s input
  exact ⟨t, CandidateProjectionSource.transfer (backend rest) ran, data⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ProjectionRun
