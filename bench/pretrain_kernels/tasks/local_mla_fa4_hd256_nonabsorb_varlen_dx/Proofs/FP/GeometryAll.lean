import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.FiniteAngleSource.Read
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullGeometry
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.GeometryAll
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open FiniteAngleSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 80 64) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  obtain ⟨t, run, cos, sin⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry.execute rest (relabel names.symm s)
  exact ⟨_, FiniteAngleSource.Read.transport _ s t run,
    local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry.move_finite (n := names) (by decide +kernel) cos,
    local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry.move_finite (n := names) (by decide +kernel) sin⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.GeometryAll
