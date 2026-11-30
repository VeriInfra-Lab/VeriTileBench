import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of803
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of807
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At969
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of816
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of510
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of515
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of519
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From961
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s961 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 961 37) s961 t := by
  obtain ⟨s965,t961⟩ := PanelSafety.Repeats.Of803.At961.execute M s961
  obtain ⟨s969,t965⟩ := PanelSafety.Repeats.Of807.At965.execute M s965
  obtain ⟨s974,t969⟩ := PanelSafety.Pointwise.At969.At969.execute M s969
  obtain ⟨s979,t974⟩ := PanelSafety.Repeats.Of816.At974.execute M s974
  obtain ⟨s984,t979⟩ := PanelSafety.Repeats.Of821.At979.execute M s979
  obtain ⟨s989,t984⟩ := PanelSafety.Repeats.Of510.At984.execute M s984
  obtain ⟨s993,t989⟩ := PanelSafety.Repeats.Of515.At989.execute M s989
  obtain ⟨s998,t993⟩ := PanelSafety.Repeats.Of519.At993.execute M s993
  exact ⟨s998, pin (t961.concat (t965.concat (t969.concat (t974.concat (t979.concat (t984.concat (t989.concat (t993)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From961
