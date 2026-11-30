import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateEarlySetup
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedCandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Setup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateSetup

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_varlen_dx
open CandidateTraceSource (names targetBody slice limits)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

abbrev Ready (s : State Word) := CandidateEarlySetup.Prepared (relabel names.symm s)

abbrev chunk := slice targetBody 620 26

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (data : ReusedCandidatePreparation.Prepared s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Ready t := by
  obtain ⟨t, ran, prepared⟩ := CandidateEarlySetup.afterPreparation rest (relabel names.symm s)
    data.projections (source_memory (names := names) rfl gradient) data.queryZero data.keyZero
  refine ⟨relabel names t, CandidateTraceSource.Setup.transport (backend rest) s t ran, ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change CandidateEarlySetup.Prepared (relabel names.symm (relabel names t))
  rw [inverse]
  exact prepared

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateSetup
