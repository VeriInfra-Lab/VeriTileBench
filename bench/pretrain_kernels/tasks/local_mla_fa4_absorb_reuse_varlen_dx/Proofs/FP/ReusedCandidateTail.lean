import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Writeback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateTail

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open CandidateTraceSource (names donorBody targetBody slice former limits join transfer)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 19000000

private theorem donorBody_layout :
    (slice donorBody 941 124 ++
      (slice donorBody 1065 84 ++
      (slice donorBody 1149 87 ++
      (slice donorBody 1236 9)))) = slice donorBody 941 304 := rfl

private theorem targetBody_layout :
    (slice targetBody 1030 124 ++
      (slice targetBody 1154 84 ++
      (slice targetBody 1238 87 ++
      (slice targetBody 1325 9)))) = slice targetBody 1030 304 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 941 304) (slice targetBody 1030 304) :=
  donorBody_layout ▸ targetBody_layout ▸ (join CandidateTraceSource.Rotary.correspondence
      (join CandidateTraceSource.Key.correspondence
      (join CandidateTraceSource.Query.correspondence
      (CandidateTraceSource.Writeback.correspondence))))

theorem capacities (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donorBody 941 304) :=
  donorBody_layout ▸ (append (CandidateTraceSource.Rotary.bounded M)
      (append (CandidateTraceSource.Key.bounded M)
      (append (CandidateTraceSource.Query.bounded M)
      ((CandidateTraceSource.Writeback.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (joined : CandidateGradientJoin.Joined (relabel names.symm s))
    (saved : FullCandidateStem.Saved (relabel names.symm s))
    (keys : AdjointMatrix.HeadKeys.Coefficients (relabel names.symm s))
    (sine : FiniteMemory (relabel names.symm s) "candidate_vto_copy_15" 8192)
    (cosine : FiniteMemory (relabel names.symm s) "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits (slice targetBody 1030 304) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, found⟩ := CandidateGradientTail.execute rest (relabel names.symm s)
    joined saved keys sine cosine
  exact ⟨relabel names t, transfer (machine rest) _ _ s t correspondence (capacities (machine rest)) ran,
    (relabel_mem names t "out" 0).trans found⟩

#axiomsClean correspondence
#axiomsClean capacities
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateTail
